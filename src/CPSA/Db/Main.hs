-- Generate a database of facts from CPSA output

-- This programs loads CPSA output.  It assembles the skeletons in the
-- output into a forest of derivation trees.  It then prints the
-- forest in S-Expression syntax.  To be loadable by Prolog, the
-- output must be filtered through cpsa4dbprolog and then sorted so
-- that clauses of one predicate are colocated.

-- The output should be used by SWI Prolog as strings must not be atoms.
-- Load the generated file using consult/1.

-- Copyright (c) 2024 The MITRE Corporation
--
-- This program is free software: you can redistribute it and/or
-- modify it under the terms of the BSD License as published by the
-- University of California.

module Main (main) where

import System.IO
import CPSA.Lib.SExpr
import CPSA.Signature (Sig, defaultSig, loadSig)
import CPSA.Algebra
import CPSA.Lib.Entry
import CPSA.Db.Loader
import CPSA.Db.Tree
import CPSA.Db.Displayer

main :: IO ()
main =
    do
      (p, (output, margin)) <- start filterOptions filterInterp
      h <- outputHandle output
      (_, ks) <- herald p margin h
      display h margin (forest $ reverse ks)
      hClose h

-- Handle the herald
herald :: PosHandle -> Int -> Handle -> IO State
herald p margin h =
    do
      x <- readSExpr p
      case x of
        Nothing -> abort "Empty input"
        Just (L pos (S _ "herald" : name : xs)) ->
          do
            rejectAlgebraHerald xs
            writeSExpr h margin (L pos [S pos "herald", name, L pos xs])
            hPutStrLn h ""
            sig <- loadSig pos (assoc "lang" xs)
            select p margin h sig Nothing
        Just (L _ (S _ "comment" : _)) ->
          herald p margin h
        x ->
          select p margin h defaultSig x

select :: PosHandle -> Int -> Handle -> Sig ->
          Maybe (SExpr Pos) -> IO State
select p margin h sig x =
    do
      writeComment h margin cpsaVersion
      writeComment h margin "CPSA Database"
      let stepper = step sig origin
      let state = ([], [])
      case x of
        Nothing -> go stepper p state
        Just x ->
            do
              next <- stepper state x
              go stepper p next

go :: (a -> SExpr Pos -> IO a) -> PosHandle -> a -> IO a
go f p a =
    loop a
    where
      loop a =
          do
            x <- readSExpr p
            case x of
              Nothing ->
                  return a
              Just x ->
                  do
                    a <- f a x
                    loop a

-- Lookup value in alist, appending values with the same key
assoc :: String -> [SExpr a] -> [SExpr a]
assoc key alist =
    concat [ rest | L _ (S _ head : rest) <- alist, key == head ]
