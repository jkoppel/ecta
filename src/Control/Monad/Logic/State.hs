-- | Continuation-passing strict-state + nondeterminism monad.
--
--   Fuses @StateT s []@ into a Church-encoded CPS representation (analogous to @LogicT@
--   with an unboxed state argument), avoiding intermediate @[(a, s)]@ cons-cell and
--   @(a, s)@ tuple allocations during backtracking search.

module Control.Monad.Logic.State (
    StateLogic(..)
  , choose
  , runStateLogic
  , evalStateLogic
  ) where

import Control.Applicative ( Alternative(..) )
import Control.Monad ( MonadPlus(..) )
import Control.Monad.State.Class ( MonadState(..) )

------------------------------------------------------------------------------

newtype StateLogic s a = StateLogic
  { unStateLogic :: forall r. (a -> s -> [r] -> [r]) -> s -> [r] -> [r] }

instance Functor (StateLogic s) where
  fmap f (StateLogic m) = StateLogic (\k -> m (k . f))
  {-# INLINE fmap #-}

instance Applicative (StateLogic s) where
  pure x = StateLogic (\k s acc -> k x s acc)
  {-# INLINE pure #-}
  StateLogic mf <*> StateLogic mx = StateLogic (\k -> mf (\f -> mx (k . f)))
  {-# INLINE (<*>) #-}

instance Monad (StateLogic s) where
  StateLogic m >>= f = StateLogic (\k -> m (\a -> unStateLogic (f a) k))
  {-# INLINE (>>=) #-}

instance MonadFail (StateLogic s) where
  fail _ = empty
  {-# INLINE fail #-}

instance Alternative (StateLogic s) where
  empty = StateLogic (\_ _ acc -> acc)
  {-# INLINE empty #-}
  StateLogic m1 <|> StateLogic m2 = StateLogic (\k s acc -> m1 k s (m2 k s acc))
  {-# INLINE (<|>) #-}

instance MonadPlus (StateLogic s) where
  mzero = empty
  {-# INLINE mzero #-}
  mplus = (<|>)
  {-# INLINE mplus #-}

instance MonadState s (StateLogic s) where
  get = StateLogic (\k s acc -> k s s acc)
  {-# INLINE get #-}
  put !s = StateLogic (\k _ acc -> k () s acc)
  {-# INLINE put #-}
  state f = StateLogic (\k s acc -> let (!a, !s') = f s in k a s' acc)
  {-# INLINE state #-}

-- | Nondeterministically choose an element from a list.
choose :: [a] -> StateLogic s a
choose xs = StateLogic (\k s acc -> foldr (\x rest -> k x s rest) acc xs)
{-# INLINE choose #-}

-- | Run a 'StateLogic' computation, returning all @(result, finalState)@ pairs.
runStateLogic :: StateLogic s a -> s -> [(a, s)]
runStateLogic (StateLogic m) s = m (\a s' acc -> (a, s') : acc) s []
{-# INLINE runStateLogic #-}

-- | Run a 'StateLogic' computation, returning all results without pairing final states.
evalStateLogic :: StateLogic s a -> s -> [a]
evalStateLogic (StateLogic m) s = m (\a _ acc -> a : acc) s []
{-# INLINE evalStateLogic #-}
