module Data.List.Extended (
    modifyAtMaybe
  , modifyAt
  ) where

import Data.Maybe ( fromMaybe )

------------------------------------------------------------------------------

-- | Modify list at index @p@ without rebuilding the list if the element did not change
--   (or if @p@ is out of bounds).
--
--   Equivalent to @xs & ix p %~ f@ from @Control.Lens@ (returning @Nothing@ when unchanged),
--   but avoids the lens traversal overhead and spine rebuilds (12/12/26: 3.8% faster across
--   the 56 solved paper benchmarks: 45.23s vs 46.95s).
modifyAtMaybe :: forall a. Eq a => Int -> (a -> a) -> [a] -> Maybe [a]
modifyAtMaybe !p f = go p
  where
    go :: Int -> [a] -> Maybe [a]
    go _ []     = Nothing
    go 0 (x:xs) = let !x' = f x
                  in if x' == x then Nothing else Just (x' : xs)
    go k (x:xs) = case go (k - 1) xs of
                    Nothing  -> Nothing
                    Just xs' -> Just (x : xs')

-- | Equivalent to @xs & ix p %~ f@ from @Control.Lens@, but avoids rebuilding the list
--   when @f@ leaves the element unchanged.
modifyAt :: Eq a => Int -> (a -> a) -> [a] -> [a]
modifyAt p f xs = fromMaybe xs (modifyAtMaybe p f xs)
