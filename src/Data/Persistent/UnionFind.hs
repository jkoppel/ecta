-- | Lightweight union-find implementation suitable for use with nondeterminism

-- Mutable union-find, as in Data.Equivalence.Monad, should be faster overall,
-- but this persistent implementation is suitable for use in nondeterministic search
-- (e.g.: in the list monad)

module Data.Persistent.UnionFind (
    UVarGen
  , initUVarGen
  , nextUVar

  , UVar
  , uvarToInt
  , intToUVar

  , UnionFind
  , empty
  , withInitialValues
  , union
  , find
  , findPure
  ) where

import Data.IntMap.Strict ( IntMap )
import qualified Data.IntMap.Strict as IntMap


----------------------------------------------------------

---------------------------
-------- UVarGen
---------------------------

newtype UVarGen = UVarGen Int
  deriving ( Eq, Ord, Show )

initUVarGen :: UVarGen
initUVarGen = UVarGen 0

nextUVar :: UVarGen -> (UVarGen, UVar)
nextUVar (UVarGen !n) = (UVarGen (n + 1), UVar n)
{-# INLINE nextUVar #-}


---------------------------
-------- UVar
---------------------------

newtype UVar = UVar Int
  deriving ( Eq, Ord, Show )

uvarToInt :: UVar -> Int
uvarToInt (UVar i) = i
{-# INLINE uvarToInt #-}

intToUVar :: Int -> UVar
intToUVar = UVar
{-# INLINE intToUVar #-}

---------------------------
-------- Union-find data structure
---------------------------

newtype UnionFind = UnionFind { getUnionFindMap :: IntMap Int }
  deriving ( Eq, Ord, Show )

empty :: UnionFind
empty = UnionFind IntMap.empty

withInitialValues :: [UVar] -> UnionFind
withInitialValues _ = empty

---------------------------
-------- Union-find operations
---------------------------

-- | Read-only representative lookup with zero allocation.
findPure :: UVar -> UnionFind -> UVar
findPure (UVar !k) (UnionFind m) = UVar (go k)
  where
    go :: Int -> Int
    go !i = case IntMap.lookup i m of
              Just !x | x >= 0 -> go x
              _                -> i
{-# INLINE findPure #-}

findWithNegSize :: Int -> IntMap Int -> (Int, Int, IntMap Int)
findWithNegSize !i m =
  case IntMap.lookup i m of
    Nothing -> (i, -1, m)
    Just !x
      | x < 0     -> (i, x, m)
      | otherwise ->
          case IntMap.lookup x m of
            Nothing          -> (x, -1, m)
            Just !y | y < 0  -> (x, y, m)
            _                ->
              let (!rep, !sz, !m') = findWithNegSize x m
              in (rep, sz, IntMap.insert i rep m')

union :: UVar -> UVar -> UnionFind -> UnionFind
union (UVar !uv1) (UVar !uv2) (UnionFind m0) =
  let (!rep1, !negSz1, !m1) = findWithNegSize uv1 m0
      (!rep2, !negSz2, !m2) = findWithNegSize uv2 m1
  in if rep1 == rep2 then
       UnionFind m2
     else if negSz1 > negSz2 then
       UnionFind (IntMap.insert rep2 (negSz1 + negSz2) (IntMap.insert rep1 rep2 m2))
     else
       UnionFind (IntMap.insert rep1 (negSz1 + negSz2) (IntMap.insert rep2 rep1 m2))

find :: UVar -> UnionFind -> (UVar, UnionFind)
find (UVar !i) (UnionFind m) =
  let (!rep, _, !m') = findWithNegSize i m
  in (UVar rep, UnionFind m')
{-# INLINE find #-}
