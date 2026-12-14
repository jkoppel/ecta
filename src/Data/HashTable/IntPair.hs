-- | Specialized open-addressed linear-probing hash table for unboxed @(Int, Int)@ keys.
--
--   Stores keys inline in a flat unboxed @Data.Vector.Primitive.Mutable.IOVector Int@
--   (16 bytes per slot, 4 slots per 64-byte cache line) with @minBound :: Int@ as the
--   empty-slot sentinel, eliminating key boxing and pointer chasing on lookup.

module Data.HashTable.IntPair (
    IntPairTable
  , new
  , newSized
  , lookup
  , insert
  , lookupOrInsert
  , reset
  ) where

import Prelude hiding ( lookup )

import Data.Bits ( (.&.), (.|.), shiftL, shiftR, xor )
import Data.IntMap.Strict ( IntMap )
import qualified Data.IntMap.Strict as IntMap
import Data.IORef ( IORef, newIORef, readIORef, writeIORef )
import qualified Data.Vector.Mutable as VM
import qualified Data.Vector.Primitive.Mutable as PUM
import Data.Word ( Word64 )

------------------------------------------------------------------------------

emptyKey :: Int
emptyKey = minBound
{-# INLINE emptyKey #-}

data TableData v = TableData
  {-# UNPACK #-} !Int
  {-# UNPACK #-} !Int
  {-# UNPACK #-} !(PUM.IOVector Int)
  {-# UNPACK #-} !(VM.IOVector v)

data IntPairTable v = IntPairTable
  {-# UNPACK #-} !(IORef (TableData v))
  {-# UNPACK #-} !(IORef Int)
  {-# UNPACK #-} !(IORef (IntMap v)) -- ^ Fallback for keys with @k1 == emptyKey@ ('minBound')

-- | Fast 64-bit multiplicative hash for two 'Int' keys.
hashPair :: Int -> Int -> Int
hashPair !k1 !k2 =
  let !h1 = fromIntegral k1 * (0x9e3779b97f4a7c15 :: Word64)
      !h2 = fromIntegral k2 * (0xbf58476d1ce4e5b9 :: Word64)
      !h  = h1 `xor` h2
  in fromIntegral (h `xor` (h `shiftR` 32))
{-# INLINE hashPair #-}

allocTableData :: Int -> IO (TableData v)
allocTableData !cap = do
  keys <- PUM.replicate (cap `shiftL` 1) emptyKey
  vals <- VM.unsafeNew cap
  let !mask    = cap - 1
      !maxLoad = (cap * 10) `shiftR` 4 -- 62.5% max load
  return $! TableData mask maxLoad keys vals

newSized :: Int -> IO (IntPairTable v)
newSized !initCap = do
  let !cap = nextPow2 (max 16 initCap)
  td <- allocTableData cap
  dataRef <- newIORef td
  sizeRef <- newIORef 0
  sentinelRef <- newIORef IntMap.empty
  return $! IntPairTable dataRef sizeRef sentinelRef
  where
    nextPow2 :: Int -> Int
    nextPow2 !n = go 16
      where
        go :: Int -> Int
        go !p | p >= n    = p
              | otherwise = go (p `shiftL` 1)

new :: IO (IntPairTable v)
new = newSized 64

lookup :: forall v. IntPairTable v -> Int -> Int -> IO (Maybe v)
lookup (IntPairTable dataRef _ sentinelRef) !k1 !k2
  | k1 == emptyKey = IntMap.lookup k2 <$> readIORef sentinelRef
  | otherwise = do
      TableData mask _ keys vals <- readIORef dataRef
      let !start = hashPair k1 k2 .&. mask
      go mask keys vals start
  where
    go :: Int -> PUM.IOVector Int -> VM.IOVector v -> Int -> IO (Maybe v)
    go !mask !keys !vals !slot = do
      let !kIdx = slot `shiftL` 1
      !k1' <- PUM.unsafeRead keys kIdx
      if k1' == k1 then do
        !k2' <- PUM.unsafeRead keys (kIdx .|. 1)
        if k2' == k2 then do
          v <- VM.unsafeRead vals slot
          return (Just v)
        else
          go mask keys vals ((slot + 1) .&. mask)
      else if k1' == emptyKey then
        return Nothing
      else
        go mask keys vals ((slot + 1) .&. mask)
{-# INLINE lookup #-}

insert :: IntPairTable v -> Int -> Int -> v -> IO ()
insert tbl@(IntPairTable dataRef sizeRef sentinelRef) !k1 !k2 v
  | k1 == emptyKey = do
      m <- readIORef sentinelRef
      writeIORef sentinelRef $! IntMap.insert k2 v m
  | otherwise = do
      td@(TableData mask maxLoad keys vals) <- readIORef dataRef
      !sz <- readIORef sizeRef
      if sz >= maxLoad then do
        grow tbl td
        insert tbl k1 k2 v
      else do
        let !start = hashPair k1 k2 .&. mask
        !isNew <- putSlot mask keys vals start k1 k2 v
        if isNew then writeIORef sizeRef (sz + 1) else return ()
{-# INLINE insert #-}

-- | Look up @(k1, k2)@ without allocating a @Maybe@ wrapper; on a miss, compute @val@,
--   insert it, and return it.
lookupOrInsert :: forall v. IntPairTable v -> Int -> Int -> v -> IO v
lookupOrInsert tbl@(IntPairTable dataRef _ sentinelRef) !k1 !k2 val
  | k1 == emptyKey = do
      m <- readIORef sentinelRef
      case IntMap.lookup k2 m of
        Just v  -> return v
        Nothing -> do
          let r = val
          m' <- readIORef sentinelRef
          writeIORef sentinelRef $! IntMap.insert k2 r m'
          return r
  | otherwise = do
      TableData mask _ keys vals <- readIORef dataRef
      let !start = hashPair k1 k2 .&. mask
      go mask keys vals start
  where
    go :: Int -> PUM.IOVector Int -> VM.IOVector v -> Int -> IO v
    go !mask !keys !vals !slot = do
      let !kIdx = slot `shiftL` 1
      !k1' <- PUM.unsafeRead keys kIdx
      if k1' == k1 then do
        !k2' <- PUM.unsafeRead keys (kIdx .|. 1)
        if k2' == k2 then
          VM.unsafeRead vals slot
        else
          go mask keys vals ((slot + 1) .&. mask)
      else if k1' == emptyKey then do
        let r = val
        insert tbl k1 k2 r
        return r
      else
        go mask keys vals ((slot + 1) .&. mask)
{-# INLINE lookupOrInsert #-}

putSlot :: forall v. Int -> PUM.IOVector Int -> VM.IOVector v -> Int -> Int -> Int -> v -> IO Bool
putSlot !mask !keys !vals = go
  where
    go :: Int -> Int -> Int -> v -> IO Bool
    go !slot !k1 !k2 v = do
      let !kIdx = slot `shiftL` 1
      !k1' <- PUM.unsafeRead keys kIdx
      if k1' == emptyKey then do
        PUM.unsafeWrite keys kIdx k1
        PUM.unsafeWrite keys (kIdx .|. 1) k2
        VM.unsafeWrite vals slot v
        return True
      else if k1' == k1 then do
        !k2' <- PUM.unsafeRead keys (kIdx .|. 1)
        if k2' == k2 then do
          VM.unsafeWrite vals slot v
          return False
        else
          go ((slot + 1) .&. mask) k1 k2 v
      else
        go ((slot + 1) .&. mask) k1 k2 v
{-# INLINE putSlot #-}

grow :: forall v. IntPairTable v -> TableData v -> IO ()
grow (IntPairTable dataRef _ _) (TableData oldMask _ oldKeys oldVals) = do
  let !oldCap = oldMask + 1
      !newCap = oldCap `shiftL` 1
  newTd@(TableData newMask _ newKeys newVals) <- allocTableData newCap
  rehash oldCap newMask newKeys newVals 0
  writeIORef dataRef newTd
  where
    rehash :: Int -> Int -> PUM.IOVector Int -> VM.IOVector v -> Int -> IO ()
    rehash !oldCap !newMask !newKeys !newVals !i
      | i >= oldCap = return ()
      | otherwise   = do
          let !kIdx = i `shiftL` 1
          !k1 <- PUM.unsafeRead oldKeys kIdx
          if k1 == emptyKey then
            rehash oldCap newMask newKeys newVals (i + 1)
          else do
            !k2 <- PUM.unsafeRead oldKeys (kIdx .|. 1)
            v   <- VM.unsafeRead oldVals i
            _   <- putSlot newMask newKeys newVals (hashPair k1 k2 .&. newMask) k1 k2 v
            rehash oldCap newMask newKeys newVals (i + 1)

reset :: IntPairTable v -> IO ()
reset (IntPairTable dataRef sizeRef sentinelRef) = do
  td <- allocTableData 64
  writeIORef dataRef td
  writeIORef sizeRef 0
  writeIORef sentinelRef IntMap.empty
