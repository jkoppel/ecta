{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE TemplateHaskell   #-}

module Data.ECTA.Internal.ECTA.Enumeration (
    TermFragment(..)
  , termFragToTruncatedTerm

  , SuspendedConstraint(..)
  , scGetPathTrie
  , scGetUVar
  , descendScs
  , UVarValue(..)

  , EnumerationState(..)
  , uvarCounter
  , uvarRepresentative
  , uvarValues
  , initEnumerationState


  , EnumerateM
  , getUVarRepresentative
  , assimilateUvarVal
  , mergeNodeIntoUVarVal
  , getUVarValue
  , getTermFragForUVar
  , runEnumerateM


  , enumerateNode
  , enumerateEdge
  , firstExpandableUVar
  , enumerateOutUVar
  , enumerateOutFirstExpandableUVar
  , enumerateFully
  , expandTermFrag
  , expandUVar

  , getAllTruncatedTerms
  , getAllTerms
  , naiveDenotation
  ) where

import Control.Monad ( guard )
import Control.Monad.State.Class ( get, put )
import Data.Bits ( (.&.), (.|.), bit, complement, countTrailingZeros )
import Data.IntMap.Strict ( IntMap )
import qualified Data.IntMap.Strict as IntMap
import qualified Data.IntSet as IntSet
import Data.List ( foldl', partition )
import Data.Maybe ( isJust )
import Data.Word ( Word64 )
import Control.Monad.Identity ( Identity )

import Control.Lens.TH ( makeLenses )
import           Pipes
import qualified Pipes.Prelude as Pipes

import Control.Monad.Logic.State ( StateLogic, choose, evalStateLogic, runStateLogic )
import Data.ECTA.Internal.ECTA.Operations
import Data.ECTA.Internal.ECTA.Type
import Data.ECTA.Paths
import Data.ECTA.Term
import           Data.Persistent.UnionFind ( UnionFind, UVar, uvarToInt, intToUVar, UVarGen )
import qualified Data.Persistent.UnionFind as UnionFind
import Data.Text.Extended.Pretty

-------------------------------------------------------------------------------


---------------------------------------------------------------------------
------------------------------- Term fragments ----------------------------
---------------------------------------------------------------------------

data TermFragment = TermFragmentNode !Symbol ![TermFragment]
                  | TermFragmentUVar !UVar
  deriving ( Eq, Ord, Show )

termFragToTruncatedTerm :: TermFragment -> Term
termFragToTruncatedTerm (TermFragmentNode s ts) = Term s (map termFragToTruncatedTerm ts)
termFragToTruncatedTerm (TermFragmentUVar uv)   = Term (Symbol $ "v" <> pretty (uvarToInt uv)) []

---------------------------------------------------------------------------
------------------------------ Enumeration state --------------------------
---------------------------------------------------------------------------

-----------------------
------- Suspended constraints
-----------------------

data SuspendedConstraint = SuspendedConstraint !PathTrie !UVar
  deriving ( Eq, Ord, Show )

scGetPathTrie :: SuspendedConstraint -> PathTrie
scGetPathTrie (SuspendedConstraint pt _) = pt
{-# INLINE scGetPathTrie #-}

scGetUVar :: SuspendedConstraint -> UVar
scGetUVar (SuspendedConstraint _ uv) = uv
{-# INLINE scGetUVar #-}

descendScs :: Int -> [SuspendedConstraint] -> [SuspendedConstraint]
descendScs !i = go
  where
    go :: [SuspendedConstraint] -> [SuspendedConstraint]
    go [] = []
    go (SuspendedConstraint pt uv : rest) =
      let !pt' = pathTrieDescend pt i
      in if isEmptyPathTrie pt' then go rest
         else SuspendedConstraint pt' uv : go rest
{-# INLINE descendScs #-}

-----------------------
------- UVarValue
-----------------------

data UVarValue = UVarUnenumerated { contents    :: !(Maybe Node)
                                  , constraints :: ![SuspendedConstraint]
                                  }
               | UVarEnumerated   { termFragment :: !TermFragment }
               | UVarEliminated
  deriving ( Eq, Ord, Show )

intersectUVarValue :: UVarValue -> UVarValue -> UVarValue
intersectUVarValue (UVarUnenumerated mn1 scs1) (UVarUnenumerated mn2 scs2) =
  let newContents = case (mn1, mn2) of
                      (Nothing, x      ) -> x
                      (x,       Nothing) -> x
                      (Just n1, Just n2) -> Just (intersect n1 n2)
      newConstraints = scs1 ++ scs2
  in UVarUnenumerated newContents newConstraints

intersectUVarValue UVarEliminated            _                         = error "intersectUVarValue: Unexpected UVarEliminated"
intersectUVarValue _                         UVarEliminated            = error "intersectUVarValue: Unexpected UVarEliminated"
intersectUVarValue _                         _                         = error "intersectUVarValue: Intersecting with enumerated value not implemented"


-----------------------
------- Top-level state
-----------------------

data EnumerationState = EnumerationState {
    _uvarCounter        :: !UVarGen
  , _uvarRepresentative :: !UnionFind
  , _uvarValues         :: !(IntMap UVarValue)
  }
  deriving ( Eq, Ord, Show )

makeLenses ''EnumerationState


initEnumerationState :: Node -> EnumerationState
initEnumerationState n = let (uvg, uv) = UnionFind.nextUVar UnionFind.initUVarGen
                         in EnumerationState uvg
                                             (UnionFind.withInitialValues [uv])
                                             (IntMap.singleton (uvarToInt uv) (UVarUnenumerated (Just n) []))



---------------------------------------------------------------------------
---------------------------- Enumeration monad ----------------------------
---------------------------------------------------------------------------

---------------------
-------- Monad
---------------------


type EnumerateM = StateLogic EnumerationState

runEnumerateM :: EnumerateM a -> EnumerationState -> [(a, EnumerationState)]
runEnumerateM = runStateLogic
{-# INLINE runEnumerateM #-}


---------------------
-------- UVar accessors
---------------------

addUVarValue :: Maybe Node -> EnumerateM UVar
addUVarValue x = do
  EnumerationState c uf vals <- get
  let (!c', !uv) = UnionFind.nextUVar c
      !vals' = IntMap.insert (uvarToInt uv) (UVarUnenumerated x []) vals
  put (EnumerationState c' uf vals')
  return uv
{-# INLINE addUVarValue #-}

getUVarValue :: UVar -> EnumerateM UVarValue
getUVarValue uv = do
  EnumerationState _ uf vals <- get
  let !rep = UnionFind.findPure uv uf
  return $ vals IntMap.! uvarToInt rep
{-# INLINE getUVarValue #-}

getTermFragForUVar :: UVar -> EnumerateM TermFragment
getTermFragForUVar uv = termFragment <$> getUVarValue uv

getUVarRepresentative :: UVar -> EnumerateM UVar
getUVarRepresentative uv = do
  EnumerationState c uf vals <- get
  let (!uv', !uf') = UnionFind.find uv uf
  put (EnumerationState c uf' vals)
  return uv'
{-# INLINE getUVarRepresentative #-}

---------------------
-------- Creating UVar's
---------------------

pecToSuspendedConstraint :: PathEClass -> EnumerateM SuspendedConstraint
pecToSuspendedConstraint pec = do
  uv <- addUVarValue Nothing
  return $ SuspendedConstraint (getPathTrie pec) uv
{-# INLINE pecToSuspendedConstraint #-}


---------------------
-------- Merging UVar's / nodes
---------------------

assimilateUvarVal :: UVar -> UVar -> EnumerateM ()
assimilateUvarVal uvTarg uvSrc
  | uvTarg == uvSrc = return ()
  | otherwise       = do
      EnumerationState c uf vals <- get
      let !srcIdx  = uvarToInt uvSrc
          !targIdx = uvarToInt uvTarg
          !srcVal  = vals IntMap.! srcIdx
      case srcVal of
        UVarEliminated -> return () -- Happens from duplicate constraints
        _              -> do
          let !targVal = vals IntMap.! targIdx
              !v = intersectUVarValue srcVal targVal
          guard (contents v /= Just EmptyNode)
          let !vals' = IntMap.insert srcIdx UVarEliminated (IntMap.insert targIdx v vals)
          put (EnumerationState c uf vals')


mergeNodeIntoUVarVal :: UVar -> Node -> [SuspendedConstraint] -> EnumerateM ()
mergeNodeIntoUVarVal uv n scs = do
  EnumerationState c uf vals <- get
  let (!uv', !uf') = UnionFind.find uv uf
      !idx = uvarToInt uv'
      !cur = vals IntMap.! idx
      !v   = intersectUVarValue (UVarUnenumerated (Just n) scs) cur
  guard (contents v /= Just EmptyNode)
  put (EnumerationState c uf' (IntMap.insert idx v vals))
{-# INLINE mergeNodeIntoUVarVal #-}


---------------------
-------- Core enumeration algorithm
---------------------

enumerateNode :: [SuspendedConstraint] -> Node -> EnumerateM TermFragment
enumerateNode _   EmptyNode = mzero
enumerateNode []  n         =
  case n of
    Mu _    -> TermFragmentUVar <$> addUVarValue (Just n)
    Node es -> enumerateEdge [] =<< choose es
    _       -> error $ "enumerateNode: unexpected node " <> show n
enumerateNode scs n         =
  let (hereConstraints, descendantConstraints) = partition (\(SuspendedConstraint pt _) -> isTerminalPathTrie pt) scs
  in case hereConstraints of
       [] -> case n of
               Mu _    -> TermFragmentUVar <$> addUVarValue (Just n)
               Node es -> enumerateEdge scs =<< choose es
               _       -> error $ "enumerateNode: unexpected node " <> show n

       (x : xs) -> do
         EnumerationState c uf0 vals <- get
         let !repX = UnionFind.findPure (scGetUVar x) uf0
             reps  = repX : map (\sc -> UnionFind.findPure (scGetUVar sc) uf0) xs
             !uf1  = foldl' (\acc sc -> UnionFind.union (scGetUVar x) (scGetUVar sc) acc) uf0 xs
             (!uv, !uf2) = UnionFind.find (scGetUVar x) uf1
         put (EnumerationState c uf2 vals)
         mapM_ (assimilateUvarVal uv) reps
         mergeNodeIntoUVarVal uv n descendantConstraints
         return $ TermFragmentUVar uv

enumerateEdge :: [SuspendedConstraint] -> Edge -> EnumerateM TermFragment
enumerateEdge scs e = do
  let cs = edgeChildren e
  case scs of
    [] -> return ()
    _  -> do
      let !numChildren = length cs
      guard $ all (\sc -> case getMaxNonemptyIndex (scGetPathTrie sc) of
                            Nothing -> True
                            Just m  -> m < numChildren) scs

  let eclasses = unsafeGetEclasses (edgeEcs e)
  scs' <- if null eclasses then return scs
          else do
            newScs <- mapM pecToSuspendedConstraint eclasses
            return (scs ++ newScs)
  case scs' of
    [] -> TermFragmentNode (edgeSymbol e) <$> mapM (enumerateNode []) cs
    _  -> TermFragmentNode (edgeSymbol e) <$> goChildren 0 scs' cs
  where
    goChildren :: Int -> [SuspendedConstraint] -> [Node] -> EnumerateM [TermFragment]
    goChildren _ _    []     = return []
    goChildren !i scs' (c:cs) = do
      t  <- enumerateNode (descendScs i scs') c
      ts <- goChildren (i + 1) scs' cs
      return (t : ts)


---------------------
-------- Enumeration-loop control
---------------------

data ExpandableUVarResult = ExpansionStuck | ExpansionDone | ExpansionNext !UVar

firstExpandableUVar :: EnumerateM ExpandableUVarResult
firstExpandableUVar = do
  EnumerationState _ uf vals <- get
  case IntMap.lookupMax vals of
    Nothing -> return ExpansionDone
    Just (maxKey, _)
      | maxKey < 64 -> return (scanWord64 uf vals)
      | otherwise   -> return (scanIntSet uf vals)
  where
    isCandidate :: UVarValue -> Bool
    isCandidate (UVarUnenumerated (Just (Mu _)) []) = False
    isCandidate (UVarUnenumerated (Just _)      _)  = True
    isCandidate _                                   = False
    {-# INLINE isCandidate #-}

    scanWord64 :: UnionFind -> IntMap UVarValue -> ExpandableUVarResult
    scanWord64 uf vals =
      let (!cands, !ruled) = IntMap.foldlWithKey' step (0 :: Word64, 0 :: Word64) vals
      in if cands == 0 then
           ExpansionDone
         else
           let !avail = cands .&. complement ruled
           in if avail == 0 then ExpansionStuck
              else ExpansionNext (intToUVar (countTrailingZeros avail))
      where
        step :: (Word64, Word64) -> Int -> UVarValue -> (Word64, Word64)
        step (!cands, !ruled) !k v =
          case v of
            UVarUnenumerated _ scs ->
              let !cands' = if isCandidate v then cands .|. bit k else cands
                  !ruled' = foldl' (\r sc -> r .|. bit (uvarToInt (UnionFind.findPure (scGetUVar sc) uf))) ruled scs
              in (cands', ruled')
            _ -> (cands, ruled)

    scanIntSet :: UnionFind -> IntMap UVarValue -> ExpandableUVarResult
    scanIntSet uf vals =
      let (!cands, !ruled) = IntMap.foldlWithKey' step (IntSet.empty, IntSet.empty) vals
      in if IntSet.null cands then
           ExpansionDone
         else
           case IntSet.minView (IntSet.difference cands ruled) of
             Nothing     -> ExpansionStuck
             Just (i, _) -> ExpansionNext (intToUVar i)
      where
        step :: (IntSet.IntSet, IntSet.IntSet) -> Int -> UVarValue -> (IntSet.IntSet, IntSet.IntSet)
        step (!cands, !ruled) !k v =
          case v of
            UVarUnenumerated _ scs ->
              let !cands' = if isCandidate v then IntSet.insert k cands else cands
                  !ruled' = foldl' (\r sc -> IntSet.insert (uvarToInt (UnionFind.findPure (scGetUVar sc) uf)) r) ruled scs
              in (cands', ruled')
            _ -> (cands, ruled)


enumerateOutUVar :: UVar -> EnumerateM TermFragment
enumerateOutUVar uv = do
  EnumerationState _ uf vals <- get
  let !uv' = UnionFind.findPure uv uf
  case vals IntMap.! uvarToInt uv' of
    UVarUnenumerated (Just n) scs -> do
      t <- case n of
             Mu _ -> enumerateNode scs (unfoldOuterRec n)
             _    -> enumerateNode scs n
      EnumerationState c1 uf1 vals1 <- get
      let !uv1 = UnionFind.findPure uv' uf1
      put (EnumerationState c1 uf1 (IntMap.insert (uvarToInt uv1) (UVarEnumerated t) vals1))
      return t
    other -> error $ "enumerateOutUVar: unexpected " <> show other

enumerateOutFirstExpandableUVar :: EnumerateM ()
enumerateOutFirstExpandableUVar = do
  muv <- firstExpandableUVar
  case muv of
    ExpansionNext uv -> void $ enumerateOutUVar uv
    ExpansionDone    -> mzero
    ExpansionStuck   -> mzero

enumerateFully :: EnumerateM ()
enumerateFully = do
  muv <- firstExpandableUVar
  case muv of
    ExpansionStuck   -> mzero
    ExpansionDone    -> return ()
    ExpansionNext uv -> enumerateOutUVar uv >> enumerateFully

---------------------
-------- Expanding an enumerated term fragment into a term
---------------------

expandTermFrag :: TermFragment -> EnumerateM Term
expandTermFrag (TermFragmentNode s ts) = Term s <$> mapM expandTermFrag ts
expandTermFrag (TermFragmentUVar uv)   = do val <- getUVarValue uv
                                            case val of
                                              UVarEnumerated t                 -> expandTermFrag t
                                              UVarUnenumerated (Just (Mu _)) _ -> return $ Term "Mu" []
                                              _                                -> error "expandTermFrag: Non-recursive, unenumerated node encountered"

expandUVar :: UVar -> EnumerateM Term
expandUVar uv = do UVarEnumerated t <- getUVarValue uv
                   expandTermFrag t


---------------------
-------- Full enumeration
---------------------

getAllTruncatedTerms :: Node -> [Term]
getAllTruncatedTerms n = map termFragToTruncatedTerm $
                         flip evalStateLogic (initEnumerationState n) $ do
                           enumerateFully
                           getTermFragForUVar (intToUVar 0)

getAllTerms :: Node -> [Term]
getAllTerms n = flip evalStateLogic (initEnumerationState n) $ do
                  enumerateFully
                  expandUVar (intToUVar 0)


-- | Inefficient enumeration
--
-- For ECTAs with 'Mu' nodes may produce an infinite list or may loop indefinitely, depending on the ECTAs. For example, for
--
-- > createMu $ \r -> Node [Edge "f" [r], Edge "a" []]
--
-- it will produce
--
-- > [ Term "a" []
-- > , Term "f" [Term "a" []]
-- > , Term "f" [Term "f" [Term "a" []]]
-- > , ...
-- > ]
--
-- This happens to work currently because non-recursive edges are interned before recursive edges.
--
-- TODO: It would be much nicer if this did fair enumeration. It would avoid the beforementioned dependency on interning
-- order, and it would give better enumeration for examples such as
--
-- > Node [Edge "h" [
-- >     createMu $ \r -> Node [Edge "f" [r], Edge "a" []]
-- >   , createMu $ \r -> Node [Edge "g" [r], Edge "b" []]
-- >   ]]
--
-- This will currently produce
--
-- > [ Term "h" [Term "a" [], Term "b" []]
-- > , Term "h" [Term "a" [], Term "g" [Term "b" []]]
-- > , Term "h" [Term "a" [], Term "g" [Term "g" [Term "b" []]]]
-- > , ..
-- > ]
--
-- where it always unfolds the /second/ argument to @h@, never the first.
naiveDenotation :: Node -> [Term]
naiveDenotation = naiveDenotationBounded Nothing

-- | set a boundary on the depth of Mu node unfolding
-- if the boundary is set to @Just n@, then @n@ levels of Mu node unfolding will be performed
-- if the boundary is set to @Nothing@, then no boundary is set and the Mu nodes will be always unfolded
naiveDenotationBounded :: Maybe Int -> Node -> [Term]
naiveDenotationBounded maxDepth node = Pipes.toList $ every (go maxDepth node)
  where
    -- | Note that this code uses the decision that f(a,a) does not satisfy the constraint 0.0=1.0 because those paths are empty.
    --   It would be equally valid to say that it does.
    ecsSatisfied :: Term -> EqConstraints -> Bool
    ecsSatisfied t ecs = all (\ps -> isJust (getPath (head ps) t) && all (\p' -> getPath (head ps) t == getPath p' t) ps)
                             (map unPathEClass $ unsafeGetEclasses ecs)

    go :: Maybe Int -> Node -> ListT Identity Term
    go _       EmptyNode = mzero
    go mbDepth n@(Mu _)  = case mbDepth of
                             Nothing            -> go Nothing (unfoldOuterRec n)
                             Just d | d <= 0    -> mzero
                                    | otherwise -> go (Just $ d - 1) (unfoldOuterRec n)
    go _       (Rec _)   = error "naiveDenotation: unexpected Rec"
    go mbDepth (Node es) = do
      e <- Select $ each es

      children <- mapM (go mbDepth) (edgeChildren e)

      let res = Term (edgeSymbol e) children
      guard $ ecsSatisfied res (edgeEcs e)
      return res
