{-# LANGUAGE CPP               #-}
{-# LANGUAGE OverloadedStrings #-}

-- For the 'Pathable' instance for 'Node'
{-# OPTIONS_GHC -Wno-orphans #-}

module Data.ECTA.Internal.ECTA.Operations (
  -- * Traversal
    pathsMatching
  , mapNodes
  , crush
  , onNormalNodes

  -- * Unfolding
  , unfoldOuterRec
  , refold
  , nodeEdges
  , unfoldBounded

  -- * Size operations
  , nodeCount
  , edgeCount
  , maxIndegree

  -- * Union
  , union

  -- * Membership
  , nodeRepresents
  , edgeRepresents

  -- * Intersection
  , intersect
  , dropRedundantEdges
  , intersectEdge

  -- * Path operations
  , requirePath
  , requirePathList

  -- * Reduction
  , withoutRedundantEdges
  , reducePartially
  , reduceEdgeIntersection
  , reduceEqConstraints

  -- * Debugging
  , getSubnodeById
  ) where


import Control.Monad.State.Strict ( evalState, State, MonadState(..), modify' )
import Data.Hashable ( hash, Hashable(..) )
import qualified Data.HashMap.Strict as HashMap
import qualified Data.IntSet as IntSet
import Data.List ( inits, nub, sort, tails )
import Data.Maybe ( catMaybes, fromMaybe )
import Data.Monoid ( Sum(..), First(..) )
import Data.Semigroup ( Max(..) )
import           Data.Map.Strict ( Map )
import qualified Data.Map.Strict as Map
import           Data.Set ( Set )
import qualified Data.Set as Set

import Control.Lens ( (&), ix, (^?), (%~) )
import Data.List.Index ( imap )

import Data.ECTA.Internal.ECTA.Type
import Data.ECTA.Internal.Paths
import Data.ECTA.Internal.Term

--   Switch the comments on these lines to switch to ekmett's original `intern` library
--   instead of our single-threaded hashtable-based reimplementation.
import Data.Interned.Extended.HashTableBased ( Id )
-- import Data.Interned ( Interned(..), unintern, Id, Cache, mkCache )
-- import Data.Interned.Extended.SingleThreaded ( intern )

import Data.Memoization ( MemoCacheTag(..), memo, memo2, memo2ById )
import Utility.Fixpoint
import Utility.EquiJoin

------------------------------------------------------------------------------------


-----------------------
------ Traversal
-----------------------

-- | Warning: Linear in number of paths, exponential in size of graph.
--   Only use for very small graphs.
pathsMatching :: (Node -> Bool) -> Node -> [Path]
pathsMatching _   EmptyNode = []
pathsMatching _   (Mu _)    = [] -- Unsound!
pathsMatching f n@(Node es) = (concat $ map pathsMatchingEdge es)
                              ++ if f n then [EmptyPath] else []
  where
    pathsMatchingEdge :: Edge -> [Path]
    pathsMatchingEdge (Edge _ ns) = concat $ imap (\i x -> map (ConsPath i) $ pathsMatching f x) ns
pathsMatching _   (Rec _)   = error $ "pathsMatching: unexpected Rec"

-- | Precondition: For all i, f (Rec i) is either a Rec node meant to represent
--                 the enclosing Mu, or contains no Rec node not beneath another Mu.
mapNodes :: (Node -> Node) -> Node -> Node
mapNodes f = go
  where
    -- | Memoized separately for each mapNodes invocation
    go :: Node -> Node
    go = memo (NameTag "mapNodes") go'
    {-# NOINLINE go #-}

    go' :: Node -> Node
    go' EmptyNode = EmptyNode
    go' (Node es) = f $ (Node $ map (\e -> setChildren e $ (map go (edgeChildren e))) es)
    go' (Mu n)    = f $ Mu (go . n)
    go' (Rec i)   = f $ Rec i

-- This name originates from the "crush" operator in the Stratego language. C.f.: the "crushtdT"
-- combinators in the KURE and compstrat libraries.
--
-- Although m is only constrained to be a monoid, crush makes no guarantees about ordering.
crush :: forall m. (Monoid m) => (Node -> m) -> Node -> m
crush f = \n -> evalState (go n) IntSet.empty
  where
    go :: (Monoid m) => Node -> State IntSet.IntSet m
    go EmptyNode             = return mempty
    go (Rec _)               = return mempty
    go n@(InternedMu mu)     = mappend (f n) <$> go (internedMuBody mu)
    go n@(InternedNode node) = do
      seen <- get
      let !nId = internedNodeId node
      if IntSet.member nId seen then
        return mempty
       else do
        modify' (IntSet.insert nId)
        mappend (f n) <$> (mconcat <$> mapM (\(Edge _ ns) -> mconcat <$> mapM go ns) (internedNodeEdges node))

onNormalNodes :: (Monoid m) => (Node -> m) -> (Node -> m)
onNormalNodes f n@(Node _) = f n
onNormalNodes _ _          = mempty

-----------------------
------ Folding
-----------------------

unfoldOuterRec :: Node -> Node
unfoldOuterRec (InternedMu mu) = internedMuUnfolded mu
unfoldOuterRec _               = error "unfoldOuterRec: Must be called on a Mu node"
{-# INLINE unfoldOuterRec #-}

nodeEdges :: Node -> [Edge]
nodeEdges (Node es) = es
nodeEdges n@(Mu _)  = nodeEdges (unfoldOuterRec n)
nodeEdges _         = []

refold :: Node -> Node
refold n | numNestedMu n == 0 = n
         | otherwise          = refoldMemo n
{-# INLINE refold #-}

refoldMemo :: Node -> Node
refoldMemo = memo (NameTag "refold") go
  where
    go :: Node -> Node
    go n = if HashMap.null muNodeMap
             then n
             else fixUnbounded (mapNodes tryUnfold) n
      where
        muNodeMap = crush (\case x@(Mu _) -> HashMap.singleton (unfoldOuterRec x) x
                                 _        -> HashMap.empty)
                          n

        tryUnfold x = case HashMap.lookup x muNodeMap of
                        Just y  -> y
                        Nothing -> x
{-# NOINLINE refoldMemo #-}

unfoldBounded :: Int -> Node -> Node
unfoldBounded 0 = mapNodes (\case Mu _ -> EmptyNode
                                  n    -> n)
unfoldBounded k = unfoldBounded (k-1) . mapNodes (\case n@(Mu _) -> unfoldOuterRec n
                                                        n        -> n)


------------
------ Size operations
------------

nodeCount :: Node -> Int
nodeCount = getSum . crush (onNormalNodes $ const $ Sum 1)

edgeCount :: Node -> Int
edgeCount = getSum . crush (onNormalNodes $ \(Node es) -> Sum (length es))

maxIndegree :: Node -> Int
maxIndegree = getMax . crush (onNormalNodes $ \(Node es) -> Max (length es))

------------
------ Membership
------------

nodeRepresents :: Node -> Term -> Bool
nodeRepresents EmptyNode _                      = False
nodeRepresents (Node es) t                      = any (\e -> edgeRepresents e t) es
nodeRepresents n@(Mu _)  t                      = nodeRepresents (unfoldOuterRec n) t
nodeRepresents _         _                      = False

edgeRepresents :: Edge -> Term -> Bool
edgeRepresents e = \t@(Term s ts) -> s == edgeSymbol e
                                  && and (zipWith nodeRepresents (edgeChildren e) ts)
                                  && all (eclassSatisfied t) (unsafeGetEclasses $ edgeEcs e)
  where
    eclassSatisfied :: Term -> PathEClass -> Bool
    eclassSatisfied t pec = allTheSame $ map (\p -> getPath p t) $ unPathEClass pec

    allTheSame :: (Eq a) => [a] -> Bool
    allTheSame =
        \case
          []   -> True
          x:xs -> go x xs
      where
        go !_ []      = True
        go !x (!y:ys) = (x == y) && (go x ys)
    {-# INLINE allTheSame #-}

------------
------ Intersect
------------

_oldIntersect :: Node -> Node -> Node
_oldIntersect = memo2 (NameTag "intersect") go
  where
    go :: Node -> Node -> Node
    go n1 n2 = refold (nodeDropRedundantEdges (doIntersect n1 n2))
{-# NOINLINE intersect #-}


-- 7/4/21: The unrolling strategy for intersection totally does not generalize beyond
-- recursive nodes which have a self cycle.
--
-- The following will enter an infinite recursion:
--  > t = createGloballyUniqueMu (\n -> Node  [Edge "a" [Node [Edge "a" [n]]]])
--  > intersect t (Node [Edge "a" [t]])
doIntersect :: Node -> Node -> Node
doIntersect EmptyNode _         = EmptyNode
doIntersect _         EmptyNode = EmptyNode
doIntersect n@(Mu _)  (Mu _)    = n -- TODO: Update for multiple Mu's
doIntersect n1@(Mu _) n2        = doIntersect (unfoldOuterRec n1) n2
doIntersect n1        n2@(Mu _) = doIntersect n1                  (unfoldOuterRec n2)
doIntersect n1@(Node es1) n2@(Node es2)
  | n1 == n2                            = n1
  | n2 <  n1                            = intersect n2 n1
                                          -- `hash` gives a unique ID of the symbol because they're interned
  | otherwise                           = let joined = hashJoin (hash . edgeSymbol) intersectEdgeSameSymbol es1 es2
                                          in Node joined
                                             --Node $ dropRedundantEdges joined
                                             --mkNodeAlreadyNubbed $ dropRedundantEdges joined
doIntersect n1 n2 = error $ "doIntersect: Unexpected " <> show n1 <> " " <> show n2


---------------
--- Subsumption checking
---------------

-- | Zero-allocation subsumption check: True iff @e2 <= e1@ (i.e. @intersectEdgeSameSymbol e1 e2 == e2@).
edgeSubsumes :: Edge -> Edge -> Bool
edgeSubsumes e1 e2
  | e1 == e2  = True
  | otherwise = ecsSubsumes (edgeEcs e1) (edgeEcs e2)
             && allChildrenSubsume (edgeChildren e1) (edgeChildren e2)
  where
    ecsSubsumes :: EqConstraints -> EqConstraints -> Bool
    ecsSubsumes EmptyConstraints _                = True
    ecsSubsumes _                EmptyConstraints = False
    ecsSubsumes ec1              ec2
      | ec1 == ec2 = True
      | otherwise  = combineEqConstraints ec1 ec2 == ec2

    allChildrenSubsume :: [Node] -> [Node] -> Bool
    allChildrenSubsume []     []     = True
    allChildrenSubsume (a:as) (b:bs) = nodeSubsumes a b && allChildrenSubsume as bs
    allChildrenSubsume _      _      = False

-- | True iff @n2 <= n1@ (i.e. @intersect n1 n2 == n2@), without constructing intersection nodes.
nodeSubsumes :: Node -> Node -> Bool
nodeSubsumes n1 n2
  | n1 == n2        = True
  | n2 == EmptyNode = True
  | n1 == EmptyNode = False
nodeSubsumes n1 n2
  | Set.null (freeVars n1) && Set.null (freeVars n2) = nodeSubsumesClosed n1 n2
  | otherwise                                        = computeSubsumes n1 n2

nodeSubsumesClosed :: Node -> Node -> Bool
nodeSubsumesClosed = memo2ById nodeIdentity nodeIdentity (NameTag "nodeSubsumes") computeSubsumes
{-# NOINLINE nodeSubsumesClosed #-}

computeSubsumes :: Node -> Node -> Bool
computeSubsumes (InternedNode nd1) (InternedNode nd2) =
  edgesSubsume (internedNodeEdges nd1) (internedNodeEdges nd2)
  where
    edgesSubsume :: [Edge] -> [Edge] -> Bool
    edgesSubsume _  [] = True
    edgesSubsume [] _  = False
    edgesSubsume es1@(e1:_) es2@(e2:_) =
      let !s1 = symbolId (edgeSymbol e1)
          !s2 = symbolId (edgeSymbol e2)
      in case compare s1 s2 of
           GT -> False -- es1 lacks symbol s2
           LT -> edgesSubsume (dropSym s1 es1) es2
           EQ -> let (g1, r1) = spanSym s1 es1
                     (g2, r2) = spanSym s2 es2
                 in all (\y -> any (\x -> edgeSubsumes x y) g1) g2
                 && edgesSubsume r1 r2

    dropSym :: Int -> [Edge] -> [Edge]
    dropSym !s (x:xs) | symbolId (edgeSymbol x) == s = dropSym s xs
    dropSym _  xs = xs

    spanSym :: Int -> [Edge] -> ([Edge], [Edge])
    spanSym !s (x:xs) | symbolId (edgeSymbol x) == s = let (g, r) = spanSym s xs in (x:g, r)
    spanSym _  xs = ([], xs)
computeSubsumes m@(InternedMu _) r@(InternedNode _) =
  nodeSubsumes (unfoldOuterRec m) r
computeSubsumes a b =
  intersect a b == b

---------------
--- Redundant edge elimination
---------------

data RuleOutRes = Keep | RuledOutBy Edge

nodeDropRedundantEdges :: Node -> Node
nodeDropRedundantEdges n@(InternedNode nd) =
  let es = internedNodeEdges nd
  in case es of
       []  -> n
       [_] -> n
       _   -> let es' = dropRedundantEdgesSorted es
              in if length es' == length es then n else mkNodePreSorted es'
nodeDropRedundantEdges n = n

-- | Drop redundant edges within a single same-symbol cluster.
reduceEdgeCluster :: [Edge] -> [Edge]
reduceEdgeCluster []     = []
reduceEdgeCluster [x]    = [x]
reduceEdgeCluster (e:xs) = case ruleOut e xs of
                             (RuledOutBy e', xs') -> reduceEdgeCluster (e':xs')
                             (Keep,          xs') -> e : reduceEdgeCluster xs'
  where
    ruleOut :: Edge -> [Edge] -> (RuleOutRes, [Edge])
    ruleOut _ []     = (Keep, [])
    ruleOut e' (x:rest)
      | edgeSubsumes e' x = ruleOut e' rest
      | edgeSubsumes x e' = (RuledOutBy x, rest)
      | otherwise         = let (res, notRuledOut) = ruleOut e' rest
                            in (res, x : notRuledOut)

nubSorted :: Eq a => [a] -> [a]
nubSorted []  = []
nubSorted [x] = [x]
nubSorted (x:y:zs) | x == y    = nubSorted (y:zs)
                   | otherwise = x : nubSorted (y:zs)

-- | Drop redundant edges from a list already sorted by @(symbolId, edgeId)@ and deduplicated.
dropRedundantEdgesSorted :: [Edge] -> [Edge]
dropRedundantEdgesSorted [] = []
dropRedundantEdgesSorted [e] = [e]
dropRedundantEdgesSorted es@(e0:_) =
  let !s = symbolId (edgeSymbol e0)
      (grp, rest) = spanSym s es
  in case grp of
       [_] -> grp ++ dropRedundantEdgesSorted rest
       _   -> reduceEdgeCluster grp ++ dropRedundantEdgesSorted rest
  where
    spanSym :: Int -> [Edge] -> ([Edge], [Edge])
    spanSym !sym (x:xs) | symbolId (edgeSymbol x) == sym = let (g, r) = spanSym sym xs in (x:g, r)
    spanSym _    xs = ([], xs)

dropRedundantEdges :: [Edge] -> [Edge]
dropRedundantEdges []  = []
dropRedundantEdges [e] = [e]
dropRedundantEdges origEs = dropRedundantEdgesSorted (nubSorted (sort origEs))

---------------
--- Edge intersection
---------------

-- | Linear merge-join over two edge lists sorted by @symbolId . edgeSymbol@,
--   deduplicating and dropping redundant edges per symbol group before interning the Node.
mergeJoinEdges :: (Edge -> Edge -> Edge) -> [Edge] -> [Edge] -> [Edge]
mergeJoinEdges f = mergeJoinGroups (symbolId . edgeSymbol) joinGroup
  where
    joinGroup :: [Edge] -> [Edge] -> [Edge]
    joinGroup g1 g2 =
      case [r | x <- g1, y <- g2, let !r = f x y, not (any (== EmptyNode) (edgeChildren r))] of
        []  -> []
        [x] -> [x]
        xs  -> reduceEdgeCluster (nubSorted (sort xs))

intersectEdge :: Edge -> Edge -> Maybe Edge
intersectEdge e1 e2
  | edgeSymbol e1 /= edgeSymbol e2 = Nothing
  | otherwise                      = Just $ intersectEdgeSameSymbol e1 e2

intersectEdgeSameSymbol :: Edge -> Edge -> Edge
intersectEdgeSameSymbol e1 e2
  | e1 == e2              = e1
  | edgeId e2 < edgeId e1 = intersectEdgeSameSymbolMemo e2 e1
  | otherwise             = intersectEdgeSameSymbolMemo e1 e2
{-# INLINE intersectEdgeSameSymbol #-}

intersectEdgeSameSymbolMemo :: Edge -> Edge -> Edge
intersectEdgeSameSymbolMemo = memo2ById edgeId edgeId (NameTag "intersectEdgeSameSymbol") go
  where
    go :: Edge -> Edge -> Edge
    go a b =
      mkEdge (edgeSymbol a)
             (zipWith intersect (edgeChildren a) (edgeChildren b))
             (edgeEcs a `combineEqConstraints` edgeEcs b)
{-# NOINLINE intersectEdgeSameSymbolMemo #-}

------------
------ New intersection
------------

intersect :: Node -> Node -> Node
intersect EmptyNode _ = EmptyNode
intersect _ EmptyNode = EmptyNode
intersect l r
  | l == r    = l
  | l > r     = intersect r l
  | Set.null (freeVars l) && Set.null (freeVars r) = intersectClosedMemo l r
  | otherwise = intersectOpen (emptyIntersectionDom, l, r)

------ Closed-term fast path

intersectClosedMemo :: Node -> Node -> Node
intersectClosedMemo = memo2ById nodeIdentity nodeIdentity (NameTag "intersectClosed") computeClosed
  where
    computeClosed :: Node -> Node -> Node
    computeClosed (InternedNode nd1) (InternedNode nd2) =
      let joined = mergeJoinEdges intersectEdgeSameSymbol
                                  (internedNodeEdges nd1)
                                  (internedNodeEdges nd2)
      in lookupRefoldedMu (mkNodePreSorted joined)
    computeClosed l'@(InternedMu mu1) r'@(InternedNode nd2)
      | internedNodeNumNestedMu nd2 == 0 || internedMuIsSimple mu1 = lookupRefoldedMu (intersect (unfoldOuterRec l') r')
    computeClosed l'@(InternedNode nd1) r'@(InternedMu mu2)
      | internedNodeNumNestedMu nd1 == 0 || internedMuIsSimple mu2 = lookupRefoldedMu (intersect l' (unfoldOuterRec r'))
    computeClosed l' r' =
      intersectOpen (emptyIntersectionDom, l', r')
{-# NOINLINE intersectClosedMemo #-}

------ Intersection internals

-- | Intersection domain
--
-- Information required to compute the intersection of open terms.
data IntersectionDom = ID {
      -- | Value of all free variables inside the term (so that we can unfold when necessary)
      idFree :: Map Id Node

      -- | Intersection problems we encountered previously (to avoid infinite unrolling)
    , idRecInt :: Set IntersectId
    }
  deriving (Show, Eq)

instance Hashable IntersectionDom where
  -- Implementation notes:
  --
  -- - Both `Map.toList` and `Set.toList` return elements in key-order, which is a suitable canonical form for hashing.
  -- - The cost of the hashing is linear in the size of the domain. If this becomes a concern, we could cache the hash.
  hashWithSalt s (ID free recInt) = hashWithSalt s (Map.toList free, Set.toList recInt)

emptyIntersectionDom :: IntersectionDom
emptyIntersectionDom = ID Map.empty Set.empty

intersectOpen :: (IntersectionDom, Node, Node) -> Node
-- Rule out empty cases first
-- This justifies the use of nodeIdentity (@i@, @j@) for the other cases
intersectOpen (_, EmptyNode, _) = EmptyNode
intersectOpen (_, _, EmptyNode) = EmptyNode
intersectOpen (dom, l, r)
  -- For closed terms, improve memoization performance by using the empty environment
  | Set.null (freeVars l) && Set.null (freeVars r) && not (Map.null (idFree dom)) = intersect l r
  -- Special case for self-intersection (equality check is cheap of course: just uses the interned 'Id')
  | l == r && Set.null (freeVars l) = l
  -- Always intersect nodes in the same order. This is important for two reasons:
  --
  -- 1. It will increase the probability of a cache hit (i.e., improve memoization)
  -- 2. It will increase the probability of being able to use 'ieRecInt'
  | l > r = intersectOpen (dom, r, l)
  | otherwise = intersectOpenMemo (dom, l, r)
{-# INLINE intersectOpen #-}

intersectOpenMemo :: (IntersectionDom, Node, Node) -> Node
{-# NOINLINE intersectOpenMemo #-}
intersectOpenMemo = memo (NameTag "intersectOpen") (\(dom, l, r) -> lookupRefoldedMu $ onNode dom l r)
  where
    onNode :: IntersectionDom -> Node -> Node -> Node
    onNode !dom l r =
        case (l, r) of
          (EmptyNode, _) -> EmptyNode
          (_, EmptyNode) -> EmptyNode

          -- If we have seen this exact problem before, refer to enclosing Mu.
          _ | Set.member (IntersectId i j) (idRecInt dom) -> Rec (RecIntersect (IntersectId i j))

          -- When encountering a 'Mu', extend the domain appropriately.
          (InternedMu l' , InternedMu r') -> maybeMu $ intersectOpen (extendEnv [(i, l), (j, r)] , internedMuBody l' , internedMuBody r')
          (InternedMu l' , _            ) -> maybeMu $ intersectOpen (extendEnv [(i, l)        ] , internedMuBody l' ,                r )
          (_             , InternedMu r') -> maybeMu $ intersectOpen (extendEnv [        (j, r)] ,                l  , internedMuBody r')

           -- When encountering a free variable, look up the corresponding value in the environment.
           -- (Recall that the case for already-seen intersection problems is are handled above.)
          (Rec l' , _     ) -> intersectOpen (dom , findFreeVar l' ,             r )
          (_      , Rec r') -> intersectOpen (dom ,             l  , findFreeVar r')

          -- Finally, the real intersection work happens here
          (InternedNode l', InternedNode r') ->
            mkNodePreSorted $ mergeJoinEdges (\e e' -> intersectOpenEdge (dom, e, e'))
                                             (internedNodeEdges l')
                                             (internedNodeEdges r')
      where
        -- Node identities (should only be used (forced) if previously established the nodes are not empty)
        i, j :: Id
        i = nodeIdentity l
        j = nodeIdentity r

        -- Extend domain when we encounter a 'Mu'
        -- We might see one or two 'Mu's (if we happen to see a 'Mu' on both sides at once)
        extendEnv :: [(Id, Node)] -> IntersectionDom
        extendEnv bindings = ID {
              idFree   = Map.union (Map.fromList bindings) (idFree dom)
            , idRecInt = Set.insert (IntersectId i j) (idRecInt dom)
            }

        -- Find value of free variables in the terms
        -- Since we assume the input terms are fully interned, we only deal with 'RecInt'.
        findFreeVar :: RecNodeId -> Node
        findFreeVar (RecInt intId) | Just n <- Map.lookup intId (idFree dom) = n
        findFreeVar recId = error $ "findFreeVar: unexpected " <> show recId

        -- We only insert a 'Mu' node when necessary.
        maybeMu :: Node -> Node
        maybeMu n
          | RecIntersect (IntersectId i j) `Set.member` freeVars n
          = Mu $ \recNode -> substFree (RecIntersect (IntersectId i j)) recNode n

          | otherwise
          = n

-- | Auxiliary to 'intersectOpen'.
intersectOpenEdge :: (IntersectionDom, Edge, Edge) -> Edge
intersectOpenEdge (dom, l, r)
  | Map.null (idFree dom) && Set.null (idRecInt dom) = intersectEdgeSameSymbol l r
  | l > r     = intersectOpenEdgeMemo (dom, r, l)
  | otherwise = intersectOpenEdgeMemo (dom, l, r)
{-# INLINE intersectOpenEdge #-}

intersectOpenEdgeMemo :: (IntersectionDom, Edge, Edge) -> Edge
{-# NOINLINE intersectOpenEdgeMemo #-}
intersectOpenEdgeMemo = memo (NameTag "intersectOpenEdge") (\(dom, l, r) -> onEdge dom l r)
  where
    onEdge :: IntersectionDom -> Edge -> Edge -> Edge
    onEdge !dom l r =
      mkEdge (edgeSymbol l)
             (zipWith (\x y -> intersectOpen (dom, x, y)) (edgeChildren l) (edgeChildren r))
             (edgeEcs l `combineEqConstraints` edgeEcs r)

------------
------ Union
------------

union :: [Node] -> Node
union ns = case filter (/= EmptyNode) ns of
             [] -> EmptyNode
             (n:rest)
               | all (== n) rest -> n
               | otherwise       ->
                   let uniq = nub (n:rest)
                   in case findSubsumingMu uniq of
                        Just m  -> m
                        Nothing -> lookupRefoldedMu (Node (concatMap nodeEdges uniq))
  where
    findSubsumingMu :: [Node] -> Maybe Node
    findSubsumingMu xs = go xs
      where
        go :: [Node] -> Maybe Node
        go [] = Nothing
        go (m@(InternedMu _):ms)
          | all (nodeSubsumes m) xs = Just m
          | otherwise               = go ms
        go (_:ms) = go ms

----------------------
------ Path operations
----------------------

---------------
--- Sharing-preserving helpers
---------------

-- | Modify list at index @p@ without rebuilding the list if the element did not change.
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

modifyAt :: Eq a => Int -> (a -> a) -> [a] -> [a]
modifyAt p f xs = fromMaybe xs (modifyAtMaybe p f xs)

modifyEdgeChild :: Int -> (Node -> Node) -> Edge -> Edge
modifyEdgeChild p f e = case modifyAtMaybe p f (edgeChildren e) of
                          Nothing  -> e
                          Just cs' -> setChildren e cs'

---------------
--- Requiring paths
---------------

requirePath :: Path -> Node -> Node
requirePath EmptyPath       n                = n
requirePath _               EmptyNode        = EmptyNode
requirePath p               n@(InternedMu _) = requirePath p (unfoldOuterRec n)
requirePath path'@(ConsPath _ _) n@(InternedNode _) = requirePathMemo path' n
requirePath _               (Rec _)          = error "requirePath: unexpected Rec"

requirePathMemo :: Path -> Node -> Node
requirePathMemo = memo2 (NameTag "requirePath") goPath
  where
    goPath :: Path -> Node -> Node
    goPath (ConsPath p ps) n@(InternedNode _) =
      modifyNode n $ map (modifyEdgeChild p (requirePath ps))
                   . filter (\e -> length (edgeChildren e) > p)
    goPath _ n = n
{-# NOINLINE requirePathMemo #-}

requirePathList :: Path -> [Node] -> [Node]
requirePathList EmptyPath       ns = ns
requirePathList (ConsPath p ps) ns = modifyAt p (requirePath ps) ns

---------------
--- Single-step path lookup
---------------

getPathStep :: Int -> Node -> Node
getPathStep _ EmptyNode        = EmptyNode
getPathStep i n@(InternedMu _) = getPathStep i (unfoldOuterRec n)
getPathStep i n@(InternedNode _) = getPathStepMemo i n
getPathStep i n = error $ "getPathStep: unexpected node " <> show n <> " at index " <> show i

getPathStepMemo :: Int -> Node -> Node
getPathStepMemo = memo2ById id nodeIdentity (NameTag "getPathStep") go
  where
    go :: Int -> Node -> Node
    go i (InternedNode nd) = union (catMaybes [edgeChildren e ^? ix i | e <- internedNodeEdges nd])
    go _ n                 = n
{-# NOINLINE getPathStepMemo #-}

---------------
--- Pathable instances
---------------

instance Pathable Node Node where
  type Emptyable Node = Node

  getPath _                EmptyNode = EmptyNode
  getPath EmptyPath        n         = n
  getPath (ConsPath p ps)  n         = getPath ps (getPathStep p n)

  getAllAtPath _               EmptyNode = []
  getAllAtPath EmptyPath       n         = [n]
  getAllAtPath p               n@(Mu _)  = getAllAtPath p (unfoldOuterRec n)
  getAllAtPath (ConsPath p ps) (Node es) = concatMap (getAllAtPath ps) (catMaybes (map goEdge es))
    where
      goEdge :: Edge -> Maybe Node
      goEdge (Edge _ ns) = ns ^? ix p
  getAllAtPath p               n         = error $ "getAllAtPath: unexpected path " <> show p <> " for node " <> show n

  modifyAtPath f EmptyPath       n         = f n
  modifyAtPath _ _               EmptyNode = EmptyNode
  modifyAtPath f p               n@(Mu _)  = modifyAtPath f p (unfoldOuterRec n)
  modifyAtPath f (ConsPath p ps) n@(Node _) = modifyNode n (map (modifyEdgeChild p (modifyAtPath f ps)))
  modifyAtPath _ p               n         = error $ "modifyAtPath: unexpected path " <> show p <> " for node " <> show n

instance Pathable [Node] Node where
  type Emptyable Node = Node

  getPath EmptyPath       ns = union ns
  getPath (ConsPath p ps) ns = case ns ^? ix p of
                                 Nothing -> EmptyNode
                                 Just n  -> getPath ps n

  getAllAtPath EmptyPath       _  = []
  getAllAtPath (ConsPath p ps) ns = case ns ^? ix p of
                                      Nothing -> []
                                      Just n  -> getAllAtPath ps n

  modifyAtPath _ EmptyPath       ns = ns
  modifyAtPath f (ConsPath p ps) ns = modifyAt p (modifyAtPath f ps) ns



------------------------------------
------ Reduction
------------------------------------

withoutRedundantEdges :: Node -> Node
withoutRedundantEdges n = mapNodes dropReds n
  where
    dropReds (Node es) = Node (dropRedundantEdges es)
    dropReds x         = x

---------------
--- Reducing Equality Constraints
---------------

------ Top-level partial reduction

reducePartially :: Node -> Node
reducePartially = reducePartially' EmptyConstraints

reducePartially' :: EqConstraints -> Node -> Node
reducePartially' EqContradiction _ = EmptyNode
reducePartially' _ EmptyNode       = EmptyNode
reducePartially' _ n@(InternedMu _) = n
reducePartially' inheritedEcs n@(InternedNode _) = reducePartiallyMemo inheritedEcs n
reducePartially' _ (Rec _) = error "reducePartially: unexpected Rec"

reducePartiallyMemo :: EqConstraints -> Node -> Node
reducePartiallyMemo = memo2ById eqConstraintsId nodeIdentity (NameTag "reducePartially'") go
  where
    go :: EqConstraints -> Node -> Node
    go ecs node@(Node _) =
      let !n' = modifyNode node $ \es -> map (reduceEdge ecs) es
      in if n' == node then node else nodeDropRedundantEdges n'
    go _   _             = error "reducePartially: unexpected non-Node"

    reduceEdge :: EqConstraints -> Edge -> Edge
    reduceEdge ecs e =
      let !e1 = reduceEdgeIntersection ecs e
      in if e1 == emptyEdge then emptyEdge
         else reduceChildrenSeq ecs e1

    reduceChildrenSeq :: EqConstraints -> Edge -> Edge
    reduceChildrenSeq ecs e
      | e == emptyEdge = emptyEdge
      | edgeEcs e == EmptyConstraints =
          let cs  = edgeChildren e
              cs' = reduceWithInheritedEcs ecs cs
          in if cs' == cs then e
             else if any (== EmptyNode) cs' then emptyEdge
             else setChildren e cs'
      | otherwise =
          let !combinedEcs = ecs `combineEqConstraints` edgeEcs e
          in if constraintsAreContradictory combinedEcs then emptyEdge
             else
               let cs0 = edgeChildren e
                   !n  = length cs0
               in case goChild 0 n combinedEcs cs0 of
                    Nothing  -> emptyEdge
                    Just cs' -> if cs' == cs0 then e else setChildren e cs'
      where
        goChild :: Int -> Int -> EqConstraints -> [Node] -> Maybe [Node]
        goChild !i !n !combEcs !cs
          | i >= n    = Just cs
          | otherwise =
              let !c = cs !! i
                  !childEcs = eqConstraintsDescend combEcs i
                  !c' = reducePartially' childEcs c
              in if c' == EmptyNode then
                   Nothing
                 else if c' == c then
                   goChild (i + 1) n combEcs cs
                 else
                   let cs1 = replaceAt i c' cs
                       -- Immediately propagate tightenings from child i to affected eclasses!
                       cs2 = reduceEqConstraintsForChild (edgeEcs e) i cs1
                   in if any (== EmptyNode) cs2 then
                        Nothing
                      else
                        goChild (i + 1) n combEcs cs2

        replaceAt :: Int -> Node -> [Node] -> [Node]
        replaceAt !0 v (_:xs) = v : xs
        replaceAt !k v (x:xs) = x : replaceAt (k - 1) v xs
        replaceAt _  _ []     = []

    -- | Reduce children with inherited constraints
    --
    -- This function is used to avoid infinite unfolding of recursive nodes,
    -- and we do this by passing constraints from the current edge and ancestors to descendants.
    -- For example, let `tau` be "any" node, and we define
    --
    -- > let n1 = Node [ mkEdge "Pair" [tau, tau] (mkEqConstraints [[path [0, 0], path [0, 1], path [1]]])]
    -- > let n2 = Node [ Edge "Pair" [tau, tau] ]
    -- > let n  = Node [ mkEdge "Pair" [n1, n2]   (mkEqConstraints [[path [0, 0], path [0, 1], path [1]]])]
    --
    -- We notice that, if we call `reducePartially n` without propagating constraints down to its children `n1` or `n2`,
    -- the `tau` can be infinitely expanded between rounds of reduction.
    --
    -- To break such cycles, we actively pass constraints down to children.
    -- In this example, we first call `reducePartially' EmptyConstraints n` at the top level, where the inherited constraint is empty,
    -- so we only need to consider the constraints from the current edge.
    -- Then, we pass the constraints `0.0=0.1=1` down to its children, and `n1` receives `0=1` and `n2` receives nothing.
    -- Next, we reduce the children of `n` by calling `reducePartially' (mkEqConstraints [[path [0], path [1]]]) n1`.
    -- At this node, we will have to combine the inherited constraints `0=1` and the local constraints `0.0=0.1=1`.
    -- Now, we can see that these two constraints contain a contradiction that requires `0=0.0=0.1`, so we can drop the edge.
    --
    -- TODO: this approach does not solve all cases of cycles. See the test case `loop2` in `src/Application/TermSearch/Utils.hs`.
    reduceWithInheritedEcs :: EqConstraints -> [Node] -> [Node]
    reduceWithInheritedEcs EqContradiction  children = map (const EmptyNode) children
    reduceWithInheritedEcs EmptyConstraints children = map (reducePartially' EmptyConstraints) children
    reduceWithInheritedEcs ecs              children = zipWith (\i -> reducePartially' (eqConstraintsDescend ecs i)) [0..] children
{-# NOINLINE reducePartiallyMemo #-}

------ Edge constraint intersection

reduceEdgeIntersection :: EqConstraints -> Edge -> Edge
reduceEdgeIntersection EqContradiction _ = emptyEdge
reduceEdgeIntersection _ e | edgeEcs e == EmptyConstraints = e
reduceEdgeIntersection ecs e = reduceEdgeIntersectionMemo ecs e
{-# INLINE reduceEdgeIntersection #-}

reduceEdgeIntersectionMemo :: EqConstraints -> Edge -> Edge
reduceEdgeIntersectionMemo = memo2ById eqConstraintsId edgeId (NameTag "reduceEdgeIntersection") go
  where
    go :: EqConstraints -> Edge -> Edge
    go ecs e = mkEdge (edgeSymbol e)
                      (reduceEqConstraints (edgeEcs e) ecs (edgeChildren e))
                      (edgeEcs e)
{-# NOINLINE reduceEdgeIntersectionMemo #-}

------ Path e-class reduction

reduceEqConstraintsForChild :: EqConstraints -> Int -> [Node] -> [Node]
reduceEqConstraintsForChild ecs !changedIdx origNs =
  let eclasses = unsafeSubsumptionOrderedEclasses ecs
      relevant = filter (\pec -> not (isEmptyPathTrie (pathTrieDescend (getPathTrie pec) changedIdx))) eclasses
  in if null relevant then origNs
     else propagateEmptyNodes $ foldr reduceEClassFast origNs relevant
  where
    propagateEmptyNodes :: [Node] -> [Node]
    propagateEmptyNodes ns = if EmptyNode `elem` ns then map (const EmptyNode) ns else ns

reduceEClassFast :: PathEClass -> [Node] -> [Node]
reduceEClassFast pec ns
  | any (== EmptyNode) ns = ns
  | otherwise =
      case unPathEClass pec of
        [p1, p2] ->
          let !a1 = getPath p1 ns
              !a2 = getPath p2 ns
          in if a1 == EmptyNode || a2 == EmptyNode then
               map (const EmptyNode) ns
             else if a1 == a2 then
               ns
             else
               let ns1 = if nodeSubsumes a1 a2 then ns else modifyAtPath (intersect a1) p2 ns
               in if any (== EmptyNode) ns1 then map (const EmptyNode) ns1
                  else if nodeSubsumes a2 a1 then ns1 else modifyAtPath (intersect a2) p1 ns1
        ps ->
          let atPs = map (`getPath` ns) ps
          in if any (== EmptyNode) atPs then
               map (const EmptyNode) ns
             else
               let targets = map intersectList (dropOnes atPs)
               in applyTargets ns (reverse ps) (reverse atPs) (reverse targets)
  where
    intersectList :: [Node] -> Node
    intersectList xs = foldr intersect (head xs) (tail xs)

    -- | dropOnes [1,2,3,4] = [[2,3,4], [1,3,4], [1,2,4], [1,2,3]]
    dropOnes :: [a] -> [[a]]
    dropOnes xs = zipWith (++) (inits xs) (tail $ tails xs)

    applyTargets :: [Node] -> [Path] -> [Node] -> [Node] -> [Node]
    applyTargets ns' []     []     []     = ns'
    applyTargets ns' (p:ps) (a:as) (t:ts)
      | t == EmptyNode   = map (const EmptyNode) ns'
      | nodeSubsumes t a = applyTargets ns' ps as ts
      | otherwise        =
          let ns'' = modifyAtPath (intersect t) p ns'
          in if any (== EmptyNode) ns'' then map (const EmptyNode) ns''
             else applyTargets ns'' ps as ts
    applyTargets ns' _ _ _ = ns'

reduceEqConstraints :: EqConstraints -> EqConstraints -> [Node] -> [Node]
reduceEqConstraints = go
  where
    propagateEmptyNodes :: [Node] -> [Node]
    propagateEmptyNodes ns = if EmptyNode `elem` ns then map (const EmptyNode) ns else ns

    go :: EqConstraints -> EqConstraints -> [Node] -> [Node]
    go ecs inheritedEcs origNs
      | constraintsAreContradictory (ecs `combineEqConstraints` inheritedEcs) = map (const EmptyNode) origNs
      | otherwise                                                             = propagateEmptyNodes $ foldr reduceEClassFast withNeededChildren eclasses
      where
        eclasses = unsafeSubsumptionOrderedEclasses ecs

        -- | TODO: Replace with a "requirePathTrie"
        withNeededChildren = foldr requirePathList origNs (ecsRequiredPaths ecs)

---------------
--- Debugging
---------------

getSubnodeById :: Node -> Id -> Maybe Node
getSubnodeById n i = getFirst $ crush (onNormalNodes $ \x -> if nodeIdentity x == i then First (Just x) else First Nothing) n
