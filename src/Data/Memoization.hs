{-# LANGUAGE CPP                   #-}
{-# LANGUAGE OverloadedStrings     #-}
{-# LANGUAGE TemplateHaskell       #-}

-- | Quick-and-dirty, thread-unsafe, hash-based memoization.

module Data.Memoization (
    MemoCacheTag(..)

  , resetAllCaches
#ifdef PROFILE_CACHES
  , getAllCacheMetrics
  , printAllCacheMetrics
#endif

  , memoIO
  , memo
  , memo2
  , memo2ById
  , memoInverseIO
  , memoInverse
  ) where

import Data.Hashable ( Hashable(..) )
import qualified Data.HashTable.IO as HT
import qualified Data.HashTable.IntPair as IntPair
import Data.Text ( Text )
import GHC.Generics ( Generic )
import GHC.IO ( unsafeDupablePerformIO )
import System.IO.Unsafe ( unsafePerformIO )

import Data.HashTable.Extended

import Data.Text.Extended.Pretty

#ifdef PROFILE_CACHES
import Data.IORef ( IORef, newIORef, readIORef, writeIORef, modifyIORef )
import Data.List ( sort )
import Data.Memoization.Metrics ( CacheMetrics(CacheMetrics) )

import qualified Data.Text.IO as Text
#endif

-----------------------------------------------------------------

-------------------------------------------------------------
------------------ Caches and cache metrics -----------------
-------------------------------------------------------------

--------------
---- Memo cache
--------------

#ifdef PROFILE_CACHES
-- | Slightly ill-named. Tracks statistics and hash tables for all memo-caches under a given tag.
--   Multiple caches may be collapsed into the same tag.
data MemoCache = MemoCache { queryCount :: !(IORef Int)
                           , missCount  :: !(IORef Int)
                           , contents   :: ![AnyHashTable]
                           }

mkCache:: AnyHashTable -> IO MemoCache
mkCache ht = MemoCache <$> newIORef 0 <*> newIORef 0 <*> pure [ht]

resetCache :: MemoCache -> IO ()
resetCache c = do
  writeIORef (queryCount c) 0
  writeIORef (missCount  c) 0
  mapM_ resetHashTable (contents c)
#else
type MemoCache = ()
#endif

bumpQueryCount :: MemoCache -> IO ()
#ifdef PROFILE_CACHES
bumpQueryCount c = modifyIORef (queryCount c) (+1)
#else
bumpQueryCount _ = return ()
#endif


bumpMissCount :: MemoCache -> IO ()
#ifdef PROFILE_CACHES
bumpMissCount c = modifyIORef (missCount c) (+1)
#else
bumpMissCount _ = return ()
#endif

--------------
---- Tags
--------------

data MemoCacheTag = NameTag Text
  deriving ( Eq, Ord, Show, Generic )

instance Hashable MemoCacheTag

mkInnerTag :: MemoCacheTag -> MemoCacheTag
mkInnerTag (NameTag t) = NameTag (t <> "-inner")

instance Pretty MemoCacheTag where
  pretty (NameTag t) = t

--------------
---- Global metrics store
--------------

#ifdef PROFILE_CACHES
memoCaches :: HT.BasicHashTable MemoCacheTag MemoCache
memoCaches = unsafePerformIO $ HT.new
{-# NOINLINE memoCaches #-}
#endif

initMetrics :: MemoCacheTag -> AnyHashTable -> IO MemoCache
#ifdef PROFILE_CACHES
initMetrics tag ht = do
    newC <- mkCache ht
    HT.mutate memoCaches
              tag
              (\case Nothing -> (Just newC, newC)
                     Just c  -> let c' = c { contents = ht : contents c}
                                 in (Just c', c'))
#else
initMetrics _ _ = return ()
#endif

resetAllCaches :: IO ()
#ifdef PROFILE_CACHES
resetAllCaches = HT.mapM_ (\(_, c) -> resetCache c) memoCaches
#else
resetAllCaches = return ()
#endif

#ifdef PROFILE_CACHES
getAllCacheMetrics :: IO [(MemoCacheTag, CacheMetrics)]
getAllCacheMetrics = HT.foldM (\l (k, v) -> getMetrics v >>= \v' -> return ((k, v') : l)) [] memoCaches
  where
    getMetrics :: MemoCache -> IO CacheMetrics
    getMetrics c = CacheMetrics <$> readIORef (queryCount c) <*> readIORef (missCount c)

printAllCacheMetrics :: IO ()
printAllCacheMetrics = do metrics <- getAllCacheMetrics
                          mapM_ (\(tag, cm)-> Text.putStrLn $ "(" <> pretty tag <> ")\t" <> pretty cm)
                                (sort metrics)
#endif

-------------------------------------------------------------
------------------------ Memoization ------------------------
-------------------------------------------------------------


lookupOrInsert :: (Eq k, Hashable k) => HT.BasicHashTable k b -> MemoCache -> k -> b -> IO b
lookupOrInsert ht cache !k val = do
    bumpQueryCount cache
    v <- HT.lookup ht k
    case v of
      Just r  -> return r
      Nothing -> do bumpMissCount cache
                    let r = val
                    HT.insert ht k r
                    return r
{-# INLINE lookupOrInsert #-}

memoIO :: forall a b. (Eq a, Hashable a) => MemoCacheTag -> (a -> b) -> IO (a -> IO b)
memoIO tag f = do
    ht :: HT.BasicHashTable a b <- HT.new
    cache <- initMetrics tag (AnyHashTable ht)
    return $ \x -> lookupOrInsert ht cache x (f x)


memo :: (Eq a, Hashable a) => MemoCacheTag -> (a -> b) -> (a -> b)
memo tag f = let f' = unsafePerformIO (memoIO tag f)
             in \x -> unsafePerformIO (f' x)

memo2 :: (Eq a, Hashable a, Eq b, Hashable b) => MemoCacheTag -> (a -> b -> c) -> a -> b -> c
memo2 tag f = memo tag (memo (mkInnerTag tag) . f)

--------------
---- ID-pair memoization
--------------

memo2ByIdIO :: forall a b c. (a -> Int) -> (b -> Int) -> MemoCacheTag -> (a -> b -> c) -> IO (a -> b -> IO c)
#ifdef PROFILE_CACHES
memo2ByIdIO idA idB tag f = do
    ht :: IntPair.IntPairTable c <- IntPair.new
    cache <- initMetrics tag (AnyIntPairTable ht)
    return $ \a b -> do
      let !k1 = idA a
          !k2 = idB b
      bumpQueryCount cache
      v <- IntPair.lookup ht k1 k2
      case v of
        Just r  -> return r
        Nothing -> do bumpMissCount cache
                      let r = f a b
                      IntPair.insert ht k1 k2 r
                      return r
#else
memo2ByIdIO idA idB _ f = do
    ht :: IntPair.IntPairTable c <- IntPair.new
    return $ \a b -> IntPair.lookupOrInsert ht (idA a) (idB b) (f a b)
#endif
{-# INLINE memo2ByIdIO #-}

-- | Memoize a two-argument function whose arguments have unique integer IDs.
memo2ById :: (a -> Int) -> (b -> Int) -> MemoCacheTag -> (a -> b -> c) -> a -> b -> c
memo2ById idA idB tag f = let f' = unsafePerformIO (memo2ByIdIO idA idB tag f)
                          in \a b -> unsafeDupablePerformIO (f' a b)
{-# INLINE memo2ById #-}

--------------
---- Inverse memoization
--------------

-- | Memoize the inverse of a function by recording @k -> x@ whenever @y@ (with @toKey y = Just k@)
--   is produced from @x@. Returns @(record, lookupInv)@, where @record x y@ stores @k -> x@ and
--   returns @y@, and @lookupInv fallback y@ returns the recorded @x@ or @fallback y@ on a miss.
memoInverseIO :: forall k a b. (Eq k, Hashable k)
              => (b -> Maybe k)
              -> MemoCacheTag
              -> IO (a -> b -> IO b, (b -> a) -> b -> IO a)
memoInverseIO toKey tag = do
    ht :: HT.BasicHashTable k a <- HT.new
    cache <- initMetrics tag (AnyHashTable ht)
    return (record ht, lookupInv ht cache)
  where
    record :: HT.BasicHashTable k a -> a -> b -> IO b
    record ht x y = do
      case toKey y of
        Just k  -> HT.insert ht k x
        Nothing -> return ()
      return y

    lookupInv :: HT.BasicHashTable k a -> MemoCache -> (b -> a) -> b -> IO a
    lookupInv ht cache fallback y =
      case toKey y of
        Nothing -> return (fallback y)
        Just k  -> do
          bumpQueryCount cache
          v <- HT.lookup ht k
          case v of
            Just x  -> return x
            Nothing -> do bumpMissCount cache
                          return (fallback y)

memoInverse :: (Eq k, Hashable k)
            => (b -> Maybe k)
            -> MemoCacheTag
            -> (a -> b -> b, (b -> a) -> b -> a)
memoInverse toKey tag =
    let (recordIO, lookupIO) = unsafePerformIO (memoInverseIO toKey tag)
    in (\x y -> unsafeDupablePerformIO (recordIO x y), \fallback y -> unsafeDupablePerformIO (lookupIO fallback y))
{-# NOINLINE memoInverse #-}
