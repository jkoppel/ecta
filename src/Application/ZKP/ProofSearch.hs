{-# LANGUAGE OverloadedStrings #-}

module Application.ZKP.ProofSearch (

  ) where

import Data.Text ( Text )

import Data.ECTA
import Data.ECTA.Paths
import Data.ECTA.Term

---------------------------------------------------


-----------------------------------
------------ Parameters -----------
-----------------------------------

max_rewrite_proof_length = 7
max_congruence_depth = 3

-----------------------------------
---------------- Types ------------
-----------------------------------

-----------
---- Base type nodes
-----------

polyType :: Node
polyType = Node [Edge "poly" []]

numberType :: Node
numberType = Node [Edge "number" []]

ecPointType :: Node
ecPointType = Node [Edge "ecPoint" []]

----------
---- Proof types
----------

eqMarker :: Node
eqMarker = Node [Edge "=" []]

eqType :: Node -> Node -> Node
eqType a b = Node [mkEdge "="
                          [eqMarker, a, b]
                          (mkEqConstraints [ [path [1, 0], path [2, 0]]])]


-----------
---- Any type
-----------

anyTypeGen :: Node -> Node
anyTypeGen anyTermNode =
    createMu (\n -> dropConstraints $
                      union [eqType anyTermNode anyTermNode, ecPointType, numberType])

anyType :: Node
anyType = createMu (\n -> dropConstraints $
                      union [eqType (anyTermGen n) (anyTermGen n), ecPointType, numberType])



-----------------------------------
-------------- Terms --------------
-----------------------------------

-----------
------ Operators
-----------

---- Field element operators
---- We use the abbreviation "FElt" because it's the same length as "Poly"

zeroElt :: Edge
zeroElt = Edge "0" []

subFElt :: Node -> Node -> Edge
subFElt a b = mkEdge "sub"
                     [numberType, a, b]
                     (mkEqConstraints [ [path [0], path [1, 0], path [2, 0]]
                                      ])


-- TODO: Should this require a proof that b != 0?
divFElt :: Node -> Node -> Edge
divFElt a b = mkEdge "div"
                     [numberType, a, b]
                     (mkEqConstraints [ [path [0], path [1, 0], path [2, 0]]
                                      ])

---- Polynomial operators

polyVar :: Edge
polyVar = Edge "x" [polyType]

appPoly :: Node -> Node -> Edge
appPoly f x = mkEdge "appPoly"
                     [numberType, f, x, polyType]
                     (mkEqConstraints [ [path [0], path [2, 0]]
                                      , [path [3], path [1, 0]]
                                      ])

subPoly :: Node -> Node -> Edge
subPoly f g = mkEdge "subPoly"
                     [polyType, f, g]
                     (mkEqConstraints [ [path [0], path[1, 0], path [2, 0]]
                                      ])         

-- TODO: Should this require a proof that g | f?
divPoly :: Node -> Node -> Edge
divPoly f g = mkEdge "divPoly"
                     [polyType, f, g]
                     (mkEqConstraints [ [path [0], path[1, 0], path [2, 0]]
                                      ])   

constPoly :: Node -> Edge
constPoly c = mkEdge "constPoly"
                     [polyType, c, numberType]
                     (mkEqConstraints [ [path [1, 0], path[2]]
                                      ])                                      



-----------------------------------
---------- Proof Terms ------------
-----------------------------------

rewriteEquality :: Node -> Edge
rewriteEquality eqProof
     = mkEdge "rewriteEquality"
              [eqType anyTerm anyTerm
               , eqProof
               , Node [rewriteTerm max_rewrite_proof_length anyTerm anyTerm]
               , Node [rewriteTerm max_rewrite_proof_length anyTerm anyTerm]
               , eqMarker]
              (mkEqConstraints [  -- Outputs of rewrites match both sides of equality
                                 [path [0, 1], path [2, 1]]
                               , [path [0, 2], path [3, 1]]

                                 -- Inputs of rewrites match both sides of input equality proof
                               , [path [1, 0, 1], path [2, 0]]
                               , [path [1, 0, 2], path [3, 0]]

                                 -- Input equality has equality type
                               , [path [1,0,0], path [4]]
                               ])


eqId :: Node -> Edge
eqId x = Edge "eqId" [eqType x x]

-----------------------------------
------------- Rewriting -----------
-----------------------------------

---------------
----- Rules
---------------

---- (f-g)(x) -> f(x)-g(x)
distributeSubPolyEval :: Edge
distributeSubPolyEval = mkEdge "distributeSubPolyEval"
                               [   Node [appPoly (Node [subPoly anyTerm anyTerm]) anyTerm]
                                 , Node [subFElt (Node [appPoly anyTerm anyTerm]) (Node [appPoly anyTerm anyTerm])]
                                 ]
                               (mkEqConstraints [ [path [0, 1, 1], path [1, 1, 1]]
                                                , [path [0, 1, 2], path [1, 2, 1]]
                                                , [path [0, 2], path [1, 1, 2], path [1, 2, 2]]
                                                ])

---- THE REVERSE DIRECTION OF THIS RULE IS INVALID
---- TODO: Should this require a proof that g(x) != 0?
-------- I'm thinking not. If x=s, then P(g(s) = 0) is infinitesimal. Otherwise....CEGAR?
---- (f/g)(x) -> f(x)/g(x)
distributeDivPolyEval :: Edge
distributeDivPolyEval = mkEdge "distributeSubPolyEval"
                               [   Node [appPoly (Node [divPoly anyTerm anyTerm]) anyTerm]
                                 , Node [divFElt (Node [appPoly anyTerm anyTerm]) (Node [appPoly anyTerm anyTerm])]
                                 ]
                               (mkEqConstraints [ [path [0, 1, 1], path [1, 1, 1]]
                                                , [path [0, 1, 2], path [1, 2, 1]]
                                                , [path [0, 2], path [1, 1, 2], path [1, 2, 2]]
                                                ])

-- x(a) -> a
applyPolyVar :: Edge
applyPolyVar = mkEdge "applyPolyVar"
                       [   Node [appPoly (Node [polyVar]) anyTerm]
                         , anyTerm
                         ]
                       (mkEqConstraints [ [path [0, 2], path [1]]
                                        ])

-- c(x) -> c
applyConstPoly :: Edge
applyConstPoly = mkEdge "applyConstPoly"
                        [   Node [appPoly (Node [constPoly anyTerm]) anyTerm]
                          , anyTerm
                          ]
                        (mkEqConstraints [ [path [0, 1, 1], path [1]]
                                         ])

------- Identity rule

-- a -> a
emptyRewrite :: Edge
emptyRewrite = mkEdge "emptyRewrite"
                       [   anyTerm
                         , anyTerm
                         ]
                       (mkEqConstraints [ [path [0], path [1]]
                                        ])

------ Congruence

congruenceConstraints :: [Int] -> [Int] -> EqConstraints
congruenceConstraints congIndices sameIndices = mkEqConstraints $
    (concatMap (\i -> [ [path [0, i], path [2, 0]]
                      , [path [1, i], path [2, 1]]])
         congIndices)
    ++
    (concatMap (\i -> [ [path [0, i], path [1, i]]])
               sameIndices)

mkBinaryOperatorCongruenceRules :: Int -> Text -> (Node -> Node -> Edge) -> [Edge]
mkBinaryOperatorCongruenceRules congruenceDepth opName op = 
    [ mkRule ("cong-" <> opName <> "-1") (congruenceConstraints [1] [2])
    , mkRule ("cong-" <> opName <> "-2") (congruenceConstraints [2] [1])
    ]
  where
    mkRule :: Text -> EqConstraints -> Edge
    mkRule ruleName ecs = 
      mkEdge (Symbol ruleName)
             [ Node [op anyTerm anyTerm]
             , Node [op anyTerm anyTerm]
             , Node (allRewriteRules (congruenceDepth - 1))
             ]
             ecs

congruenceRules :: Int -> [Edge]
congruenceRules congruenceDepth = 
    concatMap (\(name, op) -> mkBinaryOperatorCongruenceRules congruenceDepth name op)
              [ ("sub",     subFElt)
              , ("div",     divFElt)
              , ("subPoly", subPoly)
              , ("divPoly", divPoly)
              ]


---------------
----- Application
---------------

allRewriteRules :: Int -> [Edge]
allRewriteRules 0 = [distributeSubPolyEval, distributeDivPolyEval, applyPolyVar, applyConstPoly] -- Exclude emptyRewrite
allRewriteRules congruenceDepth = allRewriteRules 0 ++ congruenceRules congruenceDepth



data IsRootRewrite = RootRewrite | NotRootRewrite
  deriving ( Eq )

rewriteTerm :: Int -> Node -> Node -> Edge
rewriteTerm depth input output = rewriteTermBody depth input output RootRewrite
  where

    rewriteTermBody :: Int -> Node -> Node -> IsRootRewrite -> Edge
    rewriteTermBody d i o isRootRewrite
      = mkEdge "rewriteTerm"
               [  i
                , o
                , union ([Node $ allRewriteRules max_congruence_depth, composeRewrites (d-1)]
                            ++ if isRootRewrite == RootRewrite then [Node [emptyRewrite]] else [])
                ]
               (mkEqConstraints [ [path [0], path [2, 0]]
                                , [path [1], path [2, 1]]
                                ])

    composeRewrites :: Int -> Node
    composeRewrites 0 = EmptyNode
    composeRewrites d = Node [mkEdge "composeRewrites"
                                    [   anyTerm
                                      , anyTerm
                                      , Node [rewriteTermBody d anyTerm anyTerm NotRootRewrite]
                                      , Node [rewriteTermBody d anyTerm anyTerm NotRootRewrite]
                                      ]
                                     (mkEqConstraints [ [path [0], path [2,0]]
                                                      , [path [2, 1], path [3, 0]]
                                                      , [path [3, 1], path [1]]
                                                      ])
                             ]
                                                    





----------------------------------------------

s :: Node
s = Node [Edge "s" [numberType]]

y :: Node
y = Node [Edge "y" [numberType]]

yPoly :: Node
yPoly = Node [constPoly y]

a :: Node
a = Node [Edge "a" [numberType]]

aPoly :: Node
aPoly = Node [constPoly a]

f :: Node
f = Node [Edge "f" [polyType]]


-- Singleton node
sn :: Edge -> Node
sn e = Node [e]

-----------
------ Any term, including custom
-----------

anyTermGen :: Node -> Node
anyTermGen anyTypeNode =
    createMu (\n -> dropConstraints $
                      union [
                        Node [ zeroElt
                             , subFElt n n
                             , divFElt n n
                             , polyVar
                             , appPoly n n
                             , subPoly n n
                             , divPoly n n]

                             , s, y, yPoly, a, aPoly, f
                           ])

anyTerm :: Node
anyTerm =
    createMu (\n -> dropConstraints $
                      union [
                        Node [ zeroElt
                             , subFElt n n
                             , divFElt n n
                             , polyVar
                             , appPoly n n
                             , subPoly n n
                             , divPoly n n]

                             , s, y, yPoly, a, aPoly, f
                           ])


filterType :: Node -> Node -> Node
filterType n t =
  Node [mkEdge "filter" [t, n] (mkEqConstraints [[path [0], path [1, 0]]])]


-- Goal 0: Prove s = s, with rewriting
f0 :: Node
f0 = filterType (Node [rewriteEquality (Node [eqId s])])
                (eqType s s)

---- Goal 1: Prove x(s) = s
f1 :: Node
f1 = filterType (Node [rewriteEquality (Node [eqId (Node [appPoly (Node [polyVar]) s])])])
                (eqType (Node [appPoly (Node [polyVar]) s]) s)


---- Goal 2: Prove (x-a)(s) = s-a
f2 :: Node
f2 = filterType (Node [rewriteEquality (Node [eqId (Node [appPoly (Node [subPoly (Node [polyVar]) aPoly]) s])])])
                (eqType (Node [appPoly (Node [subPoly (Node [polyVar]) aPoly]) s]) (Node [subFElt s a]))


----- Goal 3: Prove (f(s)-y)/(s-a) = ((f-y)/(x-a))(s)
f3 :: Node
f3 = filterType (Node [rewriteEquality (sn $ appPoly (sn $ divPoly (sn $ subPoly f yPoly) (sn $ subPoly (sn polyVar) aPoly)) s)])
                (eqType (sn $ divFElt (sn $ subFElt (sn $ appPoly f s) y) (sn $ subFElt s a))
                        (sn $ appPoly (sn $ divPoly (sn $ subPoly f yPoly) (sn $ subPoly (sn polyVar) aPoly)) s))


components :: Node
components = undefined


