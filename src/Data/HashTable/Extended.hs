module Data.HashTable.Extended (
    getKeys
  , resetHashTable
  , AnyHashTable(..)
  ) where


import Data.Hashable ( Hashable )
import Data.HashTable.Class ( HashTable )
import qualified Data.HashTable.IO as HT
import qualified Data.HashTable.IntPair as IntPair


------------------------------------------------------------------------------

getKeys :: (HashTable h) => HT.IOHashTable h k v -> IO [k]
getKeys ht = HT.foldM f [] ht
  where f !l !(k, _) = return (k : l)

resetHashTable :: AnyHashTable -> IO ()
resetHashTable (AnyHashTable ht) = do
  keys <- getKeys ht
  mapM_ (\k -> HT.mutate ht k (const (Nothing, ()))) keys
resetHashTable (AnyIntPairTable ht) = IntPair.reset ht


data AnyHashTable where
  AnyHashTable    :: (HashTable h, Eq k, Hashable k) => HT.IOHashTable h k v -> AnyHashTable
  AnyIntPairTable :: IntPair.IntPairTable v -> AnyHashTable
