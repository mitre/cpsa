module CPSA.Db.Structs (Prot (..), Role (..), Skel (..),
                        SeenOp (..), seenLabel, matchTraces,
                        mtwa, forwardMtwa, coverageMtwa) where

import Control.Monad
import qualified Data.List as L
import CPSA.Algebra
import CPSA.Signature (Sig)
import CPSA.Channel (cmMatch)
import CPSA.Protocol (Trace, Event (..))
import CPSA.Lib.SExpr

{--
import System.IO.Unsafe
z :: Show a => a -> b -> b
z x y = unsafePerformIO (print x >> return y)

zz :: Show a => a -> a
zz x = z x x
--}

data Role = Role
    { rname :: String,  -- Role name
      rvars :: ![Term], -- Set of role variables
      rctx :: Context,
      rtrace :: !Trace } -- Events in causal order
    deriving Show

data Prot = Prot
    { pname :: String, -- Protocol name
      pgen :: Gen,     -- Generator for preskeletons
      roles :: [Role], -- Protocol roles including listener role
      psig :: Sig }    -- the protocol's signature
    deriving Show

data SeenOp
    = SeenOperation Int [SExpr Pos] [Int]
    | SeenHomomorphism Int Pos [Int]
    deriving Show

seenLabel :: SeenOp -> Int
seenLabel (SeenOperation l _ _) = l
seenLabel (SeenHomomorphism l _ _) = l

data Skel = Skel
    { prot :: Prot,
      kvars :: [Term], -- Skeleton vars
      kctx :: Context,
      kgen :: Gen,
      ktraces :: [Trace], --Strands
      label :: Int,             -- Label from the input or generated
                                -- by the loader
      parent :: Maybe Int,      -- Parent from the input
      -- Seen preskeletons isomorphic to cohort members
      -- with their operation field
      seen :: [SeenOp],         -- Repeated cohort members and coverage links
      alist :: [SExpr Pos] }
    deriving Show

type TraceMatcher = Trace -> Trace -> (Gen, Env) -> [(Gen, Env)]

homomorphism :: TraceMatcher -> Skel -> Skel -> [Int] -> [Env]
homomorphism matchTrace k k' mapping =
    if L.length mapping == L.length (ktraces k)
    then
        let gg = gmerge (kgen k) (kgen k') in
        let strandids = take (L.length (ktraces k)) [0..] in
        let ge = foldM (matchStrand matchTrace k k' mapping) (gg, emptyEnv) strandids in
        map snd ge
    else []

matchStrand :: TraceMatcher -> Skel -> Skel -> [Int] -> (Gen, Env) -> Int ->
               [(Gen, Env)]
matchStrand matchTrace k k' mapping env s =
    matchTrace (ktraces k !! s) (ktraces k' !! s') env
    where
      s' = mapping !! s

matchTraces :: Trace -> Trace -> (Gen, Env) -> [(Gen, Env)]
matchTraces _ [] env = [env]    -- Target can be shorter
matchTraces (In t : c) (In t' : c') env =
    do
      e <- cmMatch t t' env
      matchTraces c c' e
matchTraces (Out t : c) (Out t' : c') env =
    do
      e <- cmMatch t t' env
      matchTraces c c' e
matchTraces _ _ _ = []

mtwa :: Skel -> Skel -> [Int] -> Maybe [(SExpr (), SExpr ())]
mtwa = mtwaWith matchTraces

-- A forward step can extend a source strand or merge several strands.
forwardMtwa :: Skel -> Skel -> [Int] -> Maybe [(SExpr (), SExpr ())]
forwardMtwa source target mapping
    | any (\s -> s < 0 || s >= targetCount) mapping = Nothing
    | otherwise = mtwaWith matchSourcePrefix source target mapping
    where
      targetCount = length (ktraces target)

-- Shape coverage additionally requires an injective strand map.
coverageMtwa :: Skel -> Skel -> [Int] -> Maybe [(SExpr (), SExpr ())]
coverageMtwa source target mapping
    | length (L.nub mapping) /= length mapping = Nothing
    | otherwise = forwardMtwa source target mapping

matchSourcePrefix :: TraceMatcher
matchSourcePrefix patternTrace targetTrace env
    | length targetTrace < height = []
    | otherwise = matchTraces patternTrace (take height targetTrace) env
    where
      height = length patternTrace

mtwaWith :: TraceMatcher -> Skel -> Skel -> [Int] -> Maybe [(SExpr (), SExpr ())]
mtwaWith matchTrace k k' mapping =
    case homomorphism matchTrace k k' mapping of
      [] -> Nothing
      env : _ ->
          Just (map (displayMaplet (kctx k) rangeCtx) maplets)
          where
            maplets = reify (kvars k) env
            rangeCtx = addToContext (kctx k') (map snd maplets)

displayMaplet :: Context -> Context -> (Term, Term) ->
                 (SExpr (), SExpr ())
displayMaplet domain range (x, t) =
    (displayTerm domain x, displayTerm range t)
