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

data Ty : Set where
  bool nat word : Ty
  ix : ℕ → Ty
  arr : ℕ → Ty → Ty
  pair : Ty → Ty → Ty

Ctx = List Ty
variable
  Γ : Ctx
  a b c d e : Ty
  n : ℕ

data Var : Ctx → Ty → Set where
  vz : Var (a ∷ Γ) a
  vs : Var Γ a → Var (b ∷ Γ) a

data Red : Ty → Set where
  add maximum : Red nat
  minimum : ℕ → Red nat
  and or : Red bool

data E (Γ : Ctx) : Ty → Set where
  var : Var Γ a → E Γ a
  number : ℕ → E Γ nat
  boolean : Bool → E Γ bool
  index : Fin n → E Γ (ix n)

  plus : E Γ nat → E Γ nat → E Γ nat
  times minus divide modulo : E Γ nat → E Γ nat → E Γ nat
  less : E Γ nat → E Γ nat → E Γ bool
  both same : E Γ bool → E Γ bool → E Γ bool
  equalNat : E Γ nat → E Γ nat → E Γ bool
  
  ordinal : E Γ (ix n) → E Γ nat
  toWord : E Γ nat → E Γ word
  toNat : E Γ word → E Γ nat
  wordLit : ℕ → E Γ word
  wordAdd wordMul wordMod : E Γ word → E Γ word → E Γ word

  tuple : E Γ a → E Γ b → E Γ (pair a b)
  fst : E Γ (pair a b) → E Γ a
  snd : E Γ (pair a b) → E Γ b

  -- Each element returns (unchanged, value). Reduce the flags alongside the map.
  mapStable : E (ix n ∷ Γ) (pair bool a) → E Γ (pair bool (arr n a))
  imap : E (ix n ∷ Γ) a → E Γ (arr n a)
  -- Saturating conversion for a table with one extra sentinel slot.
  cappedIndex : E Γ nat → E Γ (ix (suc n))
  snoc : E Γ (arr n a) → E Γ a → E Γ (arr (suc n) a)
  select : E Γ (arr n a) → E Γ (ix n) → E Γ a
  at : E Γ (arr n a) → E Γ nat → E Γ a → E Γ a
  table : List ℕ → E Γ nat → E Γ nat

  notE : E Γ bool → E Γ bool
  letE : E Γ a → E (a ∷ Γ) b → E Γ b
  ifE : E Γ bool → E Γ a → E Γ a → E Γ a
  while : E Γ nat → E Γ a → E (a ∷ Γ) bool → E (a ∷ Γ) a → E Γ a
  foldShape : Red a → E (ix n ∷ Γ) a → E Γ a

  call1 : E (a ∷ []) b → E Γ a → E Γ b
  call2 : E (a ∷ b ∷ []) c → E Γ a → E Γ b → E Γ c
  call3 : E (a ∷ b ∷ c ∷ []) d → E Γ a → E Γ b → E Γ c → E Γ d
  call4 : E (a ∷ b ∷ c ∷ d ∷ []) e → E Γ a → E Γ b → E Γ c → E Γ d → E Γ e

Sem : Ty → Set
Sem bool = Bool
Sem nat = ℕ
Sem word = ℕ  -- below 2^64.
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
identity maximum = 0
identity (minimum bound) = bound
identity and = true
identity or = false
combine : Red a → Sem a → Sem a → Sem a
combine add = _+_
combine maximum = Nat._⊔_
combine (minimum bound) = Nat._⊓_
combine and = _∧_
combine or = _∨_

iterate : ℕ → (Sem a → Bool) → (Sem a → Sem a) → Sem a → Sem a
iterate zero test step x = x
iterate (suc fuel) test step x with test x
... | false = x
... | true = iterate fuel test step (step x)

open import Data.Unit using (tt)
open import Data.Fin using (fromℕ<)
open import Relation.Nullary using (yes; no)

quot rem : ℕ → ℕ → ℕ
quot x zero = 0
quot x (suc y) = x Nat./ (suc y)
rem x zero = 0
rem x (suc y) = x Nat.% (suc y)

wordBound : ℕ
wordBound = 18446744073709551616

atValue : ∀ {n a} → (Fin n → Sem a) → ℕ → Sem a → Sem a
atValue {n} f i fallback with i Nat.<? n
... | yes p = f (fromℕ< p)
... | no _ = fallback

tableValue : List ℕ → ℕ → ℕ
tableValue [] i = 0
tableValue (x ∷ xs) zero = x
tableValue (x ∷ xs) (suc i) = tableValue xs i

-- Each round combines independent adjacent pairs, carrying an odd tail.
pairRound : ∀ {A : Set} → (A → A → A) → List A → List A
pairRound f (x ∷ y ∷ xs) = f x y ∷ pairRound f xs
pairRound f xs = xs

-- n rounds suffice for n inputs. The fallback also handles smaller budgets.
treeReduce : ∀ {A : Set} → ℕ → (A → A → A) → A → List A → A
treeReduce zero f z xs = Data.List.foldr f z xs
treeReduce (suc fuel) f z [] = z
treeReduce (suc fuel) f z (x ∷ []) = f x z
treeReduce (suc fuel) f z xs@(_ ∷ _ ∷ _) =
  treeReduce fuel f z (pairRound f xs)

cap : (n i : ℕ) → Fin (suc n)
cap n i with i Nat.<? suc n
... | yes p = fromℕ< p
... | no _ = Data.Fin.fromℕ n

eval : E Γ a → Env Γ → Sem a

eval (var v) ρ = lookup v ρ
eval (number n) ρ = n
eval (boolean b) ρ = b
eval (index i) ρ = i

eval (plus x y) ρ = eval x ρ + eval y ρ
eval (times x y) ρ = eval x ρ Nat.* eval y ρ
eval (minus x y) ρ = eval x ρ Nat.∸ eval y ρ
eval (divide x y) ρ = quot (eval x ρ) (eval y ρ)
eval (modulo x y) ρ = rem (eval x ρ) (eval y ρ)
eval (less x y) ρ = does (eval x ρ Nat.<? eval y ρ)
eval (both x y) ρ = eval x ρ ∧ eval y ρ
eval (same x y) ρ with eval x ρ | eval y ρ
... | true | true = true
... | false | false = true
... | _ | _ = false
eval (equalNat x y) ρ = does (eval x ρ Nat.≟ eval y ρ)

eval (ordinal e) ρ = toℕ (eval e ρ)
eval (toWord x) ρ = rem (eval x ρ) wordBound
eval (toNat x) ρ = eval x ρ
eval (wordLit x) ρ = rem x wordBound
eval (wordAdd x y) ρ = rem (eval x ρ Nat.+ eval y ρ) wordBound
eval (wordMul x y) ρ = rem (eval x ρ Nat.* eval y ρ) wordBound
eval (wordMod x y) ρ = rem (eval x ρ) (eval y ρ)

eval (tuple x y) ρ = eval x ρ , eval y ρ
eval (fst x) ρ = proj₁ (eval x ρ)
eval (snd x) ρ = proj₂ (eval x ρ)

eval (mapStable {n = n} body) ρ =
  treeReduce n _∧_ true (Data.List.tabulate {n = n} (λ i → proj₁ (eval body (i , ρ)))) ,
  (λ i → proj₂ (eval body (i , ρ)))
eval (imap body) ρ i = eval body (i , ρ)
eval (cappedIndex {n = n} i) ρ = cap n (eval i ρ)
eval (snoc x y) ρ i = atValue (eval x ρ) (toℕ i) (eval y ρ)
eval (select x i) ρ = eval x ρ (eval i ρ)
eval (at x i fallback) ρ = atValue (eval x ρ) (eval i ρ) (eval fallback ρ)
eval (table xs i) ρ = tableValue xs (eval i ρ)

eval (notE x) ρ = Data.Bool.not (eval x ρ)
eval (letE x body) ρ = eval body (eval x ρ , ρ)
eval (ifE c x y) ρ with eval c ρ
... | true = eval x ρ
... | false = eval y ρ
eval (while fuel initial test step) ρ =
  iterate (eval fuel ρ) (λ x → eval test (x , ρ)) (λ x → eval step (x , ρ)) (eval initial ρ)
eval (foldShape {n = n} op body) ρ =
  treeReduce n (combine op) (identity op) (Data.List.tabulate {n = n} (λ i → eval body (i , ρ)))

eval (call1 body x) ρ = eval body (eval x ρ , tt)
eval (call2 body x y) ρ = eval body (eval x ρ , eval y ρ , tt)
eval (call3 body x y z) ρ = eval body (eval x ρ , eval y ρ , eval z ρ , tt)
eval (call4 body x y z w) ρ = eval body (eval x ρ , eval y ρ , eval z ρ , eval w ρ , tt)

Names : Ctx → Set
Names [] = Data.Unit.⊤ where import Data.Unit
Names (a ∷ Γ) = String × Names Γ
name : Var Γ a → Names Γ → String
name vz ρ = proj₁ ρ
name (vs v) ρ = name v (proj₂ ρ)

redName : Red a → String
redName add = "(+) 0i64"
redName maximum = "i64.max 0i64"
redName (minimum bound) = "i64.min " ++ show bound ++ "i64"
redName and = "(&&) true"
redName or = "(||) false"

binary : String → String → String → String
binary op x y = "(" ++ x ++ " " ++ op ++ " " ++ y ++ ")"

natList : List ℕ → String
natList [] = ""
natList (x ∷ []) = show x ++ "i64"
natList (x ∷ xs) = show x ++ "i64," ++ natList xs

emit : E Γ a → Names Γ → ℕ → String

emit (var v) ρ depth = name v ρ
emit (number n) ρ depth = show n ++ "i64"
emit (boolean true) ρ depth = "true"
emit (boolean false) ρ depth = "false"
emit (index i) ρ depth = show (toℕ i) ++ "i64"

emit (plus x y) ρ depth = binary "+" (emit x ρ depth) (emit y ρ depth)
emit (times x y) ρ depth = binary "*" (emit x ρ depth) (emit y ρ depth)
emit (minus x y) ρ depth = "(i64.max 0i64 " ++ binary "-" (emit x ρ depth) (emit y ρ depth) ++ ")"
emit (divide x y) ρ depth = "(if " ++ emit y ρ depth ++ " == 0 then 0i64 else " ++ binary "/" (emit x ρ depth) (emit y ρ depth) ++ ")"
emit (modulo x y) ρ depth = "(if " ++ emit y ρ depth ++ " == 0 then 0i64 else " ++ binary "%" (emit x ρ depth) (emit y ρ depth) ++ ")"
emit (less x y) ρ depth = binary "<" (emit x ρ depth) (emit y ρ depth)
emit (both x y) ρ depth = binary "&&" (emit x ρ depth) (emit y ρ depth)
emit (same x y) ρ depth = binary "==" (emit x ρ depth) (emit y ρ depth)
emit (equalNat x y) ρ depth = binary "==" (emit x ρ depth) (emit y ρ depth)

emit (ordinal e) ρ depth = emit e ρ depth
emit (toWord x) ρ depth = "(u64.i64 " ++ emit x ρ depth ++ ")"
emit (toNat x) ρ depth = "(i64.u64 " ++ emit x ρ depth ++ ")"
emit (wordLit x) ρ depth = show (rem x wordBound) ++ "u64"
emit (wordAdd x y) ρ depth = binary "+" (emit x ρ depth) (emit y ρ depth)
emit (wordMul x y) ρ depth = binary "*" (emit x ρ depth) (emit y ρ depth)
emit (wordMod x y) ρ depth = "(if " ++ emit y ρ depth ++ " == 0u64 then 0u64 else " ++ binary "%" (emit x ρ depth) (emit y ρ depth) ++ ")"

emit (tuple x y) ρ depth = "(" ++ emit x ρ depth ++ ", " ++ emit y ρ depth ++ ")"
emit (fst x) ρ depth = "(" ++ emit x ρ depth ++ ").0"
emit (snd x) ρ depth = "(" ++ emit x ρ depth ++ ").1"

emit (mapStable {n = n} body) ρ depth =
  "(let (flags, vals) = unzip (map (\\v" ++ show depth ++ " -> " ++
  emit body (("v" ++ show depth) , ρ) (suc depth) ++ ") (iota " ++ show n ++
  ")) in (reduce (&&) true flags, vals))"
emit (imap {n = n} body) ρ depth =
  "(map (\\v" ++ show depth ++ " -> " ++
  emit body (("v" ++ show depth) , ρ) (suc depth) ++ ") (iota " ++ show n ++ "))"
emit (cappedIndex {n = n} i) ρ depth =
  "(i64.min " ++ show n ++ "i64 (" ++ emit i ρ depth ++ "))"
emit (snoc x y) ρ depth = "(" ++ emit x ρ depth ++ " ++ [" ++ emit y ρ depth ++ "])"
emit (select x i) ρ depth = "(" ++ emit x ρ depth ++ ")[" ++ emit i ρ depth ++ "]"
emit (at {n = n} x i fallback) ρ depth = "(if " ++ emit i ρ depth ++ " >= 0 && " ++ emit i ρ depth ++ " < " ++ show n ++ " then (" ++ emit x ρ depth ++ ")[" ++ emit i ρ depth ++ "] else " ++ emit fallback ρ depth ++ ")"
emit (table [] i) ρ depth = "0i64"
emit (table xs@(_ ∷ _) i) ρ depth = "(if " ++ emit i ρ depth ++ " >= 0 && " ++ emit i ρ depth ++ " < " ++ show (Data.List.length xs) ++ " then ([" ++ natList xs ++ "])[" ++ emit i ρ depth ++ "] else 0i64)"

emit (notE x) ρ depth = "(!" ++ emit x ρ depth ++ ")"
emit (letE x body) ρ depth =
  "(let v" ++ show depth ++ " = " ++ emit x ρ depth ++ " in " ++
  emit body (("v" ++ show depth) , ρ) (suc depth) ++ ")"
emit (ifE c x y) ρ depth = "(if " ++ emit c ρ depth ++ " then " ++
  emit x ρ depth ++ " else " ++ emit y ρ depth ++ ")"
emit (while fuel initial test step) ρ depth =
  let x = "v" ++ show depth
      f = "fuel" ++ show depth
      names = x , ρ
  in "((loop (" ++ f ++ ", " ++ x ++ ") = (" ++ emit fuel ρ depth ++ ", " ++
     emit initial ρ depth ++ ") while " ++ f ++ " > 0 && " ++
     emit test names (suc depth) ++ " do (" ++ f ++ " - 1, " ++
     emit step names (suc depth) ++ ")).1)"
emit (foldShape {n = n} op body) ρ depth =
  "(reduce " ++ redName op ++ " (map (\\v" ++ show depth ++ " -> " ++
  emit body (("v" ++ show depth) , ρ) (suc depth) ++ ") (iota " ++ show n ++ ")))"

emit (call1 body x) ρ depth = "(let arg0 = " ++ emit x ρ depth ++ " in " ++ emit body ("arg0" , tt) 0 ++ ")"
emit (call2 body x y) ρ depth = "(let args = (" ++ emit x ρ depth ++ "," ++ emit y ρ depth ++ ") in " ++ emit body ("args.0" , "args.1" , tt) 0 ++ ")"
emit (call3 body x y z) ρ depth = "(let args = (" ++ emit x ρ depth ++ "," ++ emit y ρ depth ++ "," ++ emit z ρ depth ++ ") in " ++ emit body ("args.0" , "args.1" , "args.2" , tt) 0 ++ ")"
emit (call4 body x y z w) ρ depth = "(let args = (" ++ emit x ρ depth ++ "," ++ emit y ρ depth ++ "," ++ emit z ρ depth ++ "," ++ emit w ρ depth ++ ") in " ++ emit body ("args.0" , "args.1" , "args.2" , "args.3" , tt) 0 ++ ")"
