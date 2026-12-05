{-# OPTIONS --guardedness #-}
module LangParallel where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Fin using (Fin; toℕ)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String; _++_)
open import Data.Nat.Show using (show)
open import Relation.Nullary using (does)
import Data.Nat as Nat
open import WFC_parametric using (module ArOps)
open import IO

Intrinsically typed, scoped first-order syntax, following the CNN DSL.
data Ty : Set where
  bool nat : Ty
  ix : ℕ → Ty
  arr : ℕ → Ty → Ty
  pair : Ty → Ty → Ty

Ctx = List Ty
variable
  Γ : Ctx
  a b : Ty
  n : ℕ

data Var : Ctx → Ty → Set where
  vz : Var (a ∷ Γ) a
  vs : Var Γ a → Var (b ∷ Γ) a

data Red : Ty → Set where
  add : Red nat
  and or : Red bool

-- Only monoidal folds can be reordered. Independent writes use imap.
data E (Γ : Ctx) : Ty → Set where
  var : Var Γ a → E Γ a
  number : ℕ → E Γ nat
  boolean : Bool → E Γ bool
  index : Fin n → E Γ (ix n)
  ordinal : E Γ (ix n) → E Γ nat
  plus : E Γ nat → E Γ nat → E Γ nat
  less : E Γ nat → E Γ nat → E Γ bool
  both : E Γ bool → E Γ bool → E Γ bool
  same : E Γ bool → E Γ bool → E Γ bool
  tuple : E Γ a → E Γ b → E Γ (pair a b)
  fst : E Γ (pair a b) → E Γ a
  snd : E Γ (pair a b) → E Γ b
  letE : E Γ a → E (a ∷ Γ) b → E Γ b
  ifE : E Γ bool → E Γ a → E Γ a → E Γ a
  imap : E (ix n ∷ Γ) a → E Γ (arr n a)
  select : E Γ (arr n a) → E Γ (ix n) → E Γ a
  foldShape : Red a → E (ix n ∷ Γ) a → E Γ a
  -- At most fuel transitions, checking the predicate before each step.
  while : E Γ nat → E Γ a → E (a ∷ Γ) bool → E (a ∷ Γ) a → E Γ a

Sem : Ty → Set
Sem bool = Bool
Sem nat = ℕ
Sem (ix n) = Fin n
Sem (arr n a) = Fin n → Sem a
Sem (pair a b) = Sem a × Sem b

Env : Ctx → Set
Env [] = Data.Unit.⊤ where import Data.Unit
Env (a ∷ Γ) = Sem a × Env Γ

lookup : Var Γ a → Env Γ → Sem a
lookup vz ρ = proj₁ ρ
lookup (vs v) ρ = lookup v (proj₂ ρ)

identity : Red a → Sem a
identity add = 0
identity and = true
identity or = false
combine : Red a → Sem a → Sem a → Sem a
combine add = _+_
combine and = _∧_
combine or = _∨_

iterate : ℕ → (Sem a → Bool) → (Sem a → Sem a) → Sem a → Sem a
iterate zero test step x = x
iterate (suc fuel) test step x with test x
... | false = x
... | true = iterate fuel test step (step x)

eval : E Γ a → Env Γ → Sem a
eval (var v) ρ = lookup v ρ
eval (number n) ρ = n
eval (boolean b) ρ = b
eval (index i) ρ = i
eval (ordinal e) ρ = toℕ (eval e ρ)
eval (plus x y) ρ = eval x ρ + eval y ρ
eval (less x y) ρ = does (eval x ρ Nat.<? eval y ρ)
eval (both x y) ρ = eval x ρ ∧ eval y ρ
eval (same x y) ρ with eval x ρ | eval y ρ
... | true | true = true
... | false | false = true
... | _ | _ = false
eval (tuple x y) ρ = eval x ρ , eval y ρ
eval (fst x) ρ = proj₁ (eval x ρ)
eval (snd x) ρ = proj₂ (eval x ρ)
eval (letE x body) ρ = eval body (eval x ρ , ρ)
eval (ifE c x y) ρ with eval c ρ
... | true = eval x ρ
... | false = eval y ρ
eval (imap body) ρ i = eval body (i , ρ)
eval (select x i) ρ = eval x ρ (eval i ρ)
eval (foldShape {n = n} op body) ρ =
  ArOps.foldFin n (λ i acc → combine op (eval body (i , ρ)) acc) (identity op)
eval (while fuel initial test step) ρ =
  iterate (eval fuel ρ) (λ x → eval test (x , ρ)) (λ x → eval step (x , ρ)) (eval initial ρ)

-- Fresh names are determined by binder depth. Each binder scopes its body.
Names : Ctx → Set
Names [] = Data.Unit.⊤ where import Data.Unit
Names (a ∷ Γ) = String × Names Γ
name : Var Γ a → Names Γ → String
name vz ρ = proj₁ ρ
name (vs v) ρ = name v (proj₂ ρ)

redName : Red a → String
redName add = "(+) 0i64"
redName and = "(&&) true"
redName or = "(||) false"

binary : String → String → String → String
binary op x y = "(" ++ x ++ " " ++ op ++ " " ++ y ++ ")"

emit : E Γ a → Names Γ → ℕ → String
emit (var v) ρ depth = name v ρ
emit (number n) ρ depth = show n ++ "i64"
emit (boolean true) ρ depth = "true"
emit (boolean false) ρ depth = "false"
emit (index i) ρ depth = show (toℕ i) ++ "i64"
emit (ordinal e) ρ depth = emit e ρ depth
emit (plus x y) ρ depth = binary "+" (emit x ρ depth) (emit y ρ depth)
emit (less x y) ρ depth = binary "<" (emit x ρ depth) (emit y ρ depth)
emit (both x y) ρ depth = binary "&&" (emit x ρ depth) (emit y ρ depth)
emit (same x y) ρ depth = binary "==" (emit x ρ depth) (emit y ρ depth)
emit (tuple x y) ρ depth = "(" ++ emit x ρ depth ++ ", " ++ emit y ρ depth ++ ")"
emit (fst x) ρ depth = "(" ++ emit x ρ depth ++ ").0"
emit (snd x) ρ depth = "(" ++ emit x ρ depth ++ ").1"
emit (letE x body) ρ depth =
  "(let v" ++ show depth ++ " = " ++ emit x ρ depth ++ " in " ++
  emit body (("v" ++ show depth) , ρ) (suc depth) ++ ")"
emit (ifE c x y) ρ depth = "(if " ++ emit c ρ depth ++ " then " ++
  emit x ρ depth ++ " else " ++ emit y ρ depth ++ ")"
emit (imap {n = n} body) ρ depth =
  "(map (\\v" ++ show depth ++ " -> " ++
  emit body (("v" ++ show depth) , ρ) (suc depth) ++ ") (iota " ++ show n ++ "))"
emit (select x i) ρ depth = "(" ++ emit x ρ depth ++ ")[" ++ emit i ρ depth ++ "]"
emit (foldShape {n = n} op body) ρ depth =
  "(reduce " ++ redName op ++ " (map (\\v" ++ show depth ++ " -> " ++
  emit body (("v" ++ show depth) , ρ) (suc depth) ++ ") (iota " ++ show n ++ ")))"
emit (while fuel initial test step) ρ depth =
  let x = "v" ++ show depth
      f = "fuel" ++ show depth
      names = x , ρ
  in "((loop (" ++ f ++ ", " ++ x ++ ") = (" ++ emit fuel ρ depth ++ ", " ++
     emit initial ρ depth ++ ") while " ++ f ++ " > 0 && " ++
     emit test names (suc depth) ++ " do (" ++ f ++ " - 1, " ++
     emit step names (suc depth) ++ ")).1)"

-- Generic WFC support kernel. Neighbour candidates can come from any WaveRep.
-- Context at the scalar expression: q, direction, pattern, cell, neighbours, rules, wave.
prune : (cells patterns directions : ℕ) →
  E (arr cells (arr directions (arr patterns bool)) ∷
     arr patterns (arr directions (arr patterns bool)) ∷
     arr cells (arr patterns bool) ∷ []) (arr cells (arr patterns bool))
prune cells patterns directions = imap (imap
  (both (select (select (var (vs (vs (vs (vs vz))))) (var (vs vz))) (var vz))
    (foldShape {n = directions} and
      (foldShape {n = patterns} or
        (both
          (select (select (select (var (vs (vs (vs (vs vz)))))
            (var (vs (vs (vs vz))))) (var (vs vz))) (var vz))
          (select (select (select (var (vs (vs (vs (vs (vs vz))))))
            (var (vs (vs vz)))) (var (vs vz))) (var vz)))))))

-- A bounded loop demonstrates explicit let, loop state, and branching.
control : E (nat ∷ []) nat
control = letE (number 0)
  (while (var (vs vz)) (var vz)
    (less (var vz) (number 3))
    (ifE (less (var vz) (number 2)) (plus (var vz) (number 1)) (number 3)))

open import Data.Unit using (tt)
source : String
source = "entry prune (neighbours: [2][2][3]bool) (rules: [3][2][3]bool) (wave: [2][3]bool) =\n" ++
  emit (letE (prune 2 3 2) (var vz)) ("neighbours" , "rules" , "wave" , tt) 0 ++ "\n" ++
  "entry control (limit: i64) = " ++ emit control ("limit" , tt) 0 ++ "\n"

main : Main
main = run (putStrLn source)

-- Executable semantic checks for fuel exhaustion and early termination.
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
control-zero : eval control (0 , tt) ≡ 0
control-zero = refl
control-two : eval control (2 , tt) ≡ 2
control-two = refl
control-stop : eval control (8 , tt) ≡ 3
control-stop = refl
