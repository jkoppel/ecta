module Utility.EquiJoin (
    nubById
  , nubByIdSinglePass
  , hashClusterIdNub
  , clusterByHash
  , hashJoin
  , mergeJoinGroups
  , allRightGroupsSatisfy
  ) where

import Control.Monad ( forM_, void )
import Control.Monad.ST ( ST, runST )
import Data.Foldable ( foldrM )

import qualified Data.HashTable.ST.Cuckoo as HT

-------------------------------------
--- Hash join / clustering / nub
-------------------------------------


-- | PRECONDITION: (h x == h y) => x == y
nubById :: (a -> Int) -> [a] -> [a]
nubById _ [x] = [x]
nubById h ls = runST $ do
    ht <- HT.newSized 101
    mapM_ (\x -> HT.insert ht (h x) x) ls
    HT.foldM (\res (_, v) -> return $ v : res) [] ht

nubByIdSinglePass :: forall a. (a -> Int) -> [a] -> [a]
nubByIdSinglePass _ [x] = [x]
nubByIdSinglePass h ls = runST (go ls [] =<< HT.new)
  where
    go :: [a] -> [a] -> HT.HashTable s Int Bool -> ST s [a]
    go []     acc    _  = return acc
    go (x:xs) acc ht = do alreadyPresent <- HT.mutate ht
                                                      (h x)
                                                      (\case Nothing -> (Just True, False)
                                                             Just _  -> (Just True, True))
                          if alreadyPresent then
                            go xs acc ht
                          else
                            go xs (x:acc) ht


maybeAddToHt :: v -> Maybe [v] -> (Maybe [v], ())
maybeAddToHt v = \case Nothing -> (Just [v], ())
                       Just vs -> (Just (v : vs), ())

-- This is testing slower than running clusterByHash and nubByIdSinglePass separately. How?
hashClusterIdNub :: (a -> Int) -> (a -> Int) -> [a] -> [[a]]
hashClusterIdNub _ _ [x] = [[x]]
hashClusterIdNub hCluster hNub ls = runST $ do
    clusters <- HT.new
    seen <- HT.new

    forM_ ls $ \x -> do
      alreadyPresent <- HT.mutate seen
                                  (hNub x)
                                  (\case Nothing -> (Just True, False)
                                         Just _  -> (Just True, True))
      if alreadyPresent then
        return ()
       else do
        void $ HT.mutate clusters (hCluster x) (maybeAddToHt x)

    HT.foldM (\res (_, vs) -> return $ vs : res) [] clusters

clusterByHash :: (a -> Int) -> [a] -> [[a]]
clusterByHash h ls = runST $ do
    ht <- HT.new
    mapM_ (\x -> HT.mutate ht (h x) (maybeAddToHt x)) ls
    HT.foldM (\res (_, vs) -> return $ vs : res) [] ht

hashJoin :: (a -> Int) -> (a -> a -> b) -> [a] -> [a] -> [b]
hashJoin h j l1 l2 = runST $ do
    ht2 <- HT.new
    mapM_ (\x -> HT.mutate ht2 (h x) (maybeAddToHt x)) l2
    foldrM (\x res -> do maybeCluster <- HT.lookup ht2 (h x)
                         case maybeCluster of
                           Nothing  -> return res
                           Just vs2 -> return $ [j x v2 | v2 <- vs2] ++ res )
           []
           l1

-------------------------------------
--- Merge join
-------------------------------------

-- | Linear merge-join over two lists sorted by @key@, applying @onGroup@ to each matching key group.
mergeJoinGroups :: forall k a b. Ord k => (a -> k) -> ([a] -> [a] -> [b]) -> [a] -> [a] -> [b]
mergeJoinGroups _ _ [] _ = []
mergeJoinGroups _ _ _ [] = []
mergeJoinGroups key onGroup xs@(x:_) ys@(y:_) =
  case compare k1 k2 of
    LT -> mergeJoinGroups key onGroup (dropKey k1 xs) ys
    GT -> mergeJoinGroups key onGroup xs (dropKey k2 ys)
    EQ -> let (g1, rest1) = spanKey k1 xs
              (g2, rest2) = spanKey k2 ys
          in onGroup g1 g2 ++ mergeJoinGroups key onGroup rest1 rest2
  where
    !k1 = key x
    !k2 = key y

    dropKey :: k -> [a] -> [a]
    dropKey !k (z:zs) | key z == k = dropKey k zs
    dropKey _  zs = zs

    spanKey :: k -> [a] -> ([a], [a])
    spanKey !k (z:zs) | key z == k = let (g, r) = spanKey k zs in (z:g, r)
    spanKey _  zs = ([], zs)
{-# INLINE mergeJoinGroups #-}

-- | Check that every key group in the second sorted list has a matching key group in the first
--   sorted list satisfying @p g1 g2@.
allRightGroupsSatisfy :: forall k a. Ord k => (a -> k) -> ([a] -> [a] -> Bool) -> [a] -> [a] -> Bool
allRightGroupsSatisfy _ _ _  [] = True
allRightGroupsSatisfy _ _ [] _  = False
allRightGroupsSatisfy key p xs@(x:_) ys@(y:_) =
  case compare k1 k2 of
    GT -> False
    LT -> allRightGroupsSatisfy key p (dropWhile (\z -> key z == k1) xs) ys
    EQ -> let (g1, rest1) = span (\z -> key z == k1) xs
              (g2, rest2) = span (\z -> key z == k2) ys
          in p g1 g2 && allRightGroupsSatisfy key p rest1 rest2
  where
    !k1 = key x
    !k2 = key y
{-# INLINE allRightGroupsSatisfy #-}
