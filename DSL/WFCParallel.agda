{-# OPTIONS --guardedness #-}
module WFCParallel where

open import LangParallel hiding (n; a; b; c; d; e; Γ)
open import Data.String using (String; _++_)
open import Data.Product using (_,_) renaming (proj₁ to first; proj₂ to second)
open import Data.Unit using (tt)
open import Data.Nat using (ℕ; suc; _+_; _*_)
open import Data.List using (List; []; _∷_; map) renaming (_++_ to append)
open import Data.Bool using (true; false)
open import WFC_parametric using (module ArOps)
open ArOps using (shapeSize; rank) renaming (S to Sh; ι to dim; _⊗_ to _×ₛ_)
import Data.Fin
import Data.Nat.Show
open import Text.Printf using (printf)
open import IO

-- Core algorithms are typed terms. Only declarations and external -1 sentinels
-- are printed outside emit. Natural intermediate values must fit signed i64.
axes : Sh → ℕ → List (Data.Product._×_ ℕ ℕ)
axes (dim n) stride = (n , stride) ∷ []
axes (x ×ₛ y) stride = append (axes x (stride * shapeSize y)) (axes y stride)

module Operations (cell patterns : Sh) where
  n = shapeSize cell
  k = shapeSize patterns
  dirs = 2 * rank cell
  Wave = arr n (arr k bool)
  Rules = arr k (arr dirs (arr k bool))
  Neighbours = arr n (arr dirs (arr k bool))
  Result = pair nat Wave
  extents = map first (axes cell 1)
  steps = map second (axes cell 1)

  -- Geometry is independent of the wave. Build it once per entry, outside
  -- both loops. Only coordinate arithmetic needs natural ordinals here.
  Links = arr n (arr dirs (ix (suc n)))
  links : ∀ {Γ} → E Γ Links
  links =
    (imap
      {n = n}
      (imap
        {n = dirs}
        (letE
          (divide (ordinal (var vz)) (number (2)))
          (letE
            (table extents (var vz))
            (letE
              (table steps (var (vs vz)))
              (letE
                (modulo (divide (ordinal (var (vs (vs (vs (vs vz)))))) (var vz)) (var (vs vz)))
                (letE
                  (equalNat (modulo (ordinal (var (vs (vs (vs (vs vz)))))) (number (2))) (number (0)))
                  (letE
                    (ifE
                      (var vz)
                      (equalNat (var (vs vz)) (number (0)))
                      (notE (less (plus (var (vs vz)) (number (1))) (var (vs (vs (vs vz)))))))
                    (ifE
                      (var vz)
                      (index (Data.Fin.fromℕ n))
                      (cappedIndex
                        (ifE
                          (var (vs vz))
                          (minus
                            (ordinal (var (vs (vs (vs (vs (vs (vs (vs vz)))))))))
                            (var (vs (vs (vs vz)))))
                          (plus
                            (ordinal (var (vs (vs (vs (vs (vs (vs (vs vz)))))))))
                            (var (vs (vs (vs vz))))))))))))))))

  -- The last row is the halo. Both gathers have statically bounded indices.
  gather : E (Wave ∷ arr k bool ∷ Links ∷ []) Neighbours
  gather = letE (snoc (var vz) (var (vs vz)))
    (imap (imap
      (select (var (vs (vs vz)))
        (select (select (var (vs (vs (vs (vs (vs vz)))))) (var (vs vz))) (var vz)))))

  neighboursWithHalo : E (Wave ∷ arr k bool ∷ []) Neighbours
  neighboursWithHalo = call3 gather (var vz) (var (vs vz)) links

  -- Default boundary policy: every exterior pattern is allowed.
  neighbours : E (Wave ∷ []) (Neighbours)
  neighbours =
    (call2 neighboursWithHalo (var vz) (imap {n = k} (boolean (true))))

  -- Stage 2: only the chosen cell loses candidates; all other cells are preserved.
  observe : E (nat ∷ nat ∷ Wave ∷ []) (Wave)
  observe =
    (imap
      {n = n}
      (imap
        {n = k}
        (both
          (select (select (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var vz))
          -- External observe arguments are naturals, so compare ordinals.
          (ifE
            (equalNat (ordinal (var (vs vz))) (var (vs (vs vz))))
            (equalNat (ordinal (var vz)) (var (vs (vs (vs vz)))))
            (boolean (true))))))

  -- Count candidates using an associative sum.
  countRow : E (arr k bool ∷ []) (nat)
  countRow =
    (foldShape
      {n = k}
      add
      (ifE (select (var (vs vz)) (var vz)) (number (1)) (number (0))))

  counts : E (Wave ∷ []) (arr n nat)
  counts =
    (imap
      {n = n}
      (call1 countRow (select (var (vs vz)) (var vz))))

  consistent : E (Wave ∷ []) (bool)
  consistent =
    (foldShape
      {n = n}
      and
      (less
        (number (0))
        (call1 countRow (select (var (vs vz)) (var vz)))))

  -- Minimum eligible count followed by maximum index+1. Zero means no choice.
  mrvOne : E (Wave ∷ []) (nat)
  mrvOne =
    (letE
      (call1 counts (var vz))
      (letE
        (foldShape
          {n = n}
          (minimum (suc k))
          (letE
            (select (var (vs vz)) (var vz))
            (ifE (less (number (1)) (var vz)) (var vz) (number (suc k)))))
        (foldShape
          {n = n}
          maximum
          (letE
            (select (var (vs (vs vz))) (var vz))
            (ifE
              (both (less (number (1)) (var vz)) (equalNat (var vz) (var (vs (vs vz)))))
              -- MRV encodes a successful index as its ordinal plus one.
              (plus (ordinal (var (vs vz))) (number (1)))
              (number (0)))))))

  -- Ordered rank selection; zero means empty row. Seed arithmetic is u64.
  chooseOne : E (word ∷ arr k bool ∷ []) (nat)
  chooseOne =
    (letE
      (call1 countRow (var (vs vz)))
      (letE
        (toNat (wordMod (var (vs vz)) (toWord (var vz))))
        (snd
          (snd
            (while
              (number (k))
              (tuple (number (0)) (tuple (number (0)) (number (0))))
              (less (fst (var vz)) (number (k)))
              (letE
                (fst (var vz))
                (letE
                  (fst (snd (var (vs vz))))
                  (letE
                    (snd (snd (var (vs (vs vz)))))
                    (tuple
                      (plus (var (vs (vs vz))) (number (1)))
                      (ifE
                        -- The while counter is a nat. Its guard carries no Fin proof.
                        (at
                          (var (vs (vs (vs (vs (vs (vs (vs vz))))))))
                          (var (vs (vs vz)))
                          (boolean (false)))
                        (tuple
                          (plus (var (vs vz)) (number (1)))
                          (ifE
                            (equalNat (var (vs vz)) (var (vs (vs (vs (vs vz))))))
                            (plus (var (vs (vs vz))) (number (1)))
                            (var vz)))
                        (tuple (var (vs vz)) (var vz))))))))))))

  -- Stage 3. Read through links directly, without a [n][dirs][k] gather.
  -- The two maps return stability and the new wave from the same updates.
  sweep : E (Rules ∷ Wave ∷ Links ∷ []) (pair bool Wave)
  sweep =
    letE (snoc (var (vs vz)) (imap (boolean true)))
      (mapStable (mapStable
        (letE (select (select (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var vz))
          (letE (both (var vz) supported)
            (tuple (same (var (vs vz)) (var vz)) (var vz))))))
    where
    -- Context: old candidate, pattern, cell, padded wave, rules, wave, links.
    supported : E (bool ∷ ix k ∷ ix n ∷ arr (suc n) (arr k bool) ∷
                   Rules ∷ Wave ∷ Links ∷ []) bool
    supported = foldShape {n = dirs} and
      (letE (select (select (var (vs (vs (vs (vs (vs (vs (vs vz))))))))
                      (var (vs (vs (vs vz))))) (var vz))
        -- q, neighbour index, direction, old, pattern, cell, padded wave, rules, ...
        (foldShape {n = k} or
          (both
            (select (select (var (vs (vs (vs (vs (vs (vs vz))))))) (var (vs vz))) (var vz))
            (select (select (select (var (vs (vs (vs (vs (vs (vs (vs vz))))))))
              (var (vs (vs (vs (vs vz)))))) (var (vs (vs vz)))) (var vz)))))

  pruneWith : E (Rules ∷ Wave ∷ Links ∷ []) Wave
  pruneWith = snd sweep

  prune : E (Rules ∷ Wave ∷ []) Wave
  prune = call3 pruneWith (var vz) (var (vs vz)) links

  -- Every non-stable sweep removes at least one of the n*k candidates.
  propagateWith : E (Rules ∷ Wave ∷ Links ∷ []) Wave
  propagateWith = snd
    (while (number (suc (n * k)))
      (tuple (boolean false) (var (vs vz)))
      (notE (fst (var vz)))
      (call3 sweep (var (vs vz)) (snd (var vz)) (var (vs (vs (vs vz))))))

  propagate : E (Rules ∷ Wave ∷ []) (Wave)
  propagate = call3 propagateWith (var vz) (var (vs vz)) links

  -- Stage 4: status 0 Done, 1 Fail, 2 OffLimit, 3 Continue.
  runStepWith : E (word ∷ Rules ∷ Wave ∷ Links ∷ []) (Result)
  runStepWith =
    (ifE
      (notE (call1 consistent (var (vs (vs vz)))))
      (tuple (number (1)) (var (vs (vs vz))))
      (letE
        (call1 mrvOne (var (vs (vs vz))))
        (ifE
          (equalNat (var vz) (number (0)))
          (tuple (number (0)) (var (vs (vs (vs vz)))))
          (letE
            (call2
              chooseOne
              (var (vs vz))
              -- MRV returns a nat sentinel, so subtraction cannot produce ix n.
              (at (var (vs (vs (vs vz)))) (minus (var vz) (number (1))) (imap {n = k} (boolean (false)))))
            (ifE
              (equalNat (var vz) (number (0)))
              (tuple (number (1)) (var (vs (vs (vs (vs vz))))))
              (letE
                (call3
                  propagateWith
                  (var (vs (vs (vs vz))))
                  (call3
                    observe
                    (minus (var (vs vz)) (number (1)))
                    (minus (var vz) (number (1)))
                    (var (vs (vs (vs (vs vz))))))
                  (var (vs (vs (vs (vs (vs vz)))))))
                (tuple (ifE (call1 consistent (var vz)) (number (3)) (number (1))) (var vz))))))))

  runStep : E (word ∷ Rules ∷ Wave ∷ []) (Result)
  runStep = call4 runStepWith (var vz) (var (vs vz)) (var (vs (vs vz))) links

  -- Explicit modulo-2^64 arithmetic followed by modulo 2^32.
  nextSeed : E (word ∷ []) (word)
  nextSeed =
    (wordMod
      (wordAdd (wordMul (wordLit (1664525)) (var vz)) (wordLit (1013904223)))
      (wordLit (4294967296)))

  -- State is (seed,(status,wave)); stop before stepping if fuel is exhausted.
  runLimit : E (nat ∷ word ∷ Rules ∷ Wave ∷ []) (Result)
  runLimit = letE links
    (letE
      (while
        (var (vs vz))
        (tuple (var (vs (vs vz))) (tuple (number 3) (var (vs (vs (vs (vs vz)))))))
        (equalNat (fst (snd (var vz))) (number 3))
        (tuple
          (call1 nextSeed (fst (var vz)))
          (call4 runStepWith (fst (var vz)) (var (vs (vs (vs (vs vz)))))
            (snd (snd (var vz))) (var (vs vz)))))
      (tuple
        (ifE (equalNat (fst (snd (var vz))) (number 3)) (number 2) (fst (snd (var vz))))
        (snd (snd (var vz)))))

  -- Public complete runner uses n+1 steps, preserving the existing algorithm.
  runWFC : E (word ∷ Rules ∷ Wave ∷ []) (Result)
  runWFC =
    (call4 runLimit (number (suc n)) (var vz) (var (vs vz)) (var (vs (vs vz))))

emitWFC : Sh → Sh → String
emitWFC cell patterns =
  let open Operations cell patterns in
  printf "type wave = [%u][%u]bool\ntype rules = [%u][%u][%u]bool\n" n k k dirs k ++
  printf "entry neighbours_with_halo (w: wave) (halo: [%u]bool) =\n  " k ++ emit neighboursWithHalo ("w" , "halo" , tt) 0 ++ "\n" ++
  "entry neighbours (w: wave) =\n  " ++ emit neighbours ("w" , tt) 0 ++ "\n" ++
  "entry observe (i: i64) (p: i64) (w: wave) =\n  " ++ emit observe ("i" , "p" , "w" , tt) 0 ++ "\n" ++
  "entry counts (w: wave) =\n  " ++ emit counts ("w" , tt) 0 ++ "\n" ++
  "entry consistent (w: wave) =\n  " ++ emit consistent ("w" , tt) 0 ++ "\n" ++
  "entry mrv_one (w: wave) =\n  " ++ emit mrvOne ("w" , tt) 0 ++ "\n" ++
  printf "entry choose_one (seed: u64) (row: [%u]bool) =\n  " k ++ emit chooseOne ("seed" , "row" , tt) 0 ++ "\n" ++
  "entry prune (prop: rules) (w: wave) =\n  " ++ emit prune ("prop" , "w" , tt) 0 ++ "\n" ++
  "entry propagate (prop: rules) (w: wave) =\n  " ++ emit propagate ("prop" , "w" , tt) 0 ++ "\n" ++
  "entry run_step (seed: u64) (prop: rules) (w: wave) =\n  " ++ emit runStep ("seed" , "prop" , "w" , tt) 0 ++ "\n" ++
  "entry next_seed (seed: u64) =\n  " ++ emit nextSeed ("seed" , tt) 0 ++ "\n" ++
  "entry run_limit (limit: i64) (seed: u64) (prop: rules) (w: wave) =\n  " ++ emit runLimit ("limit" , "seed" , "prop" , "w" , tt) 0 ++ "\n" ++
  "entry run_wfc (seed: u64) (prop: rules) (w: wave) =\n  " ++ emit runWFC ("seed" , "prop" , "w" , tt) 0 ++ "\n" ++
  "entry mrv (w: wave) = mrv_one w - 1i64\nentry choose (seed: u64) (row: [" ++ Data.Nat.Show.show k ++ "]bool) = choose_one seed row - 1i64\n"

source : String
source = emitWFC (dim 4 ×ₛ (dim 4 ×ₛ dim 4)) (dim 4)
main : Main
main = run (putStrLn source)
