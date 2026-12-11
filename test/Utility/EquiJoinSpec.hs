module Utility.EquiJoinSpec ( spec) where

import Data.List ( nub, sort )

import Test.Hspec
import Test.QuickCheck

import Utility.EquiJoin

-----------------------------------------------------------------

spec :: Spec
spec = do
  describe "hash utilities" $ do
    it "nubById is same as nub" $
      property $ \(xs :: [Int]) -> sort (nub xs) == sort (nubById id xs)