module Data.List.Extended (
    foldlMaybe
  ) where

------------------------------------------------------------------------------

-- | Strict left fold with 'Maybe' short-circuiting.
--   Stops immediately on 'Nothing' without inspecting the rest of the list.
foldlMaybe :: (b -> a -> Maybe b) -> b -> [a] -> Maybe b
foldlMaybe _ !acc []     = Just acc
foldlMaybe f !acc (x:xs) = case f acc x of
                             Nothing   -> Nothing
                             Just acc' -> foldlMaybe f acc' xs
{-# INLINE foldlMaybe #-}
