module CPSA.Options (Options(..), defaultOptions) where

-- CPSA options and default values

data Options = Options {
      optFile :: Maybe FilePath, -- Nothing specifies standard output
      optAnalyze :: Bool,        -- False when only expanding macros
      optNoIsoChk :: Bool, -- True when not performing isomorphism checks
      optCheckNoncesFirst :: Bool, -- True when checking nonces first
      optTryOldStrandsFirst :: Bool, -- True when visiting old strands first
      optTryYoungNodesFirst :: Bool, -- True when visiting young nodes first
      optGoalsSat :: Bool , -- True when goals satisfied stops tree expansion
      optGlobalShapes :: Bool,  -- True when doing global shape check
      optDeorig :: Bool,        -- True when deorigination alternatives on
      optSmallEscapeSets :: Bool, -- True when using the original, narrower
                                   -- escape-set check instead of treating
                                   -- variables outside the pov as free
      optLimit :: Int,          -- Step count limit
      optBound :: Int,          -- Strand cound bound
      optDepth :: Int,          -- Tree depth bound
      optMargin :: Int,         -- Output line length
      optIndent :: Int }        -- Pretty printing indent
    deriving Show

defaultOptions :: Options
defaultOptions = Options {
  optFile = Nothing,
  optAnalyze = True,
  optNoIsoChk = False,
  optCheckNoncesFirst = False,
  optTryOldStrandsFirst = False,
  optTryYoungNodesFirst = False,
  optGoalsSat = False,
  optGlobalShapes = True,
  optDeorig = True,
  optSmallEscapeSets = False,
  optLimit = 2000,
  optBound = 12,
  optDepth = 0,                 -- Infinite
  optMargin = 72,
  optIndent = 2 }
