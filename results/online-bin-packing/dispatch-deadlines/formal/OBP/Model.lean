import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace OBP
structure Item where
  a : ℝ
  d : ℝ
  s : ℝ

abbrev Bin := Multiset Item
def vol (b : Bin) : ℝ := (b.map Item.s).sum
def Valid : List Item → Prop
  | [] => True
  | x :: xs => Valid xs ∧ (∀ y ∈ xs, y.a ≤ x.a) ∧ x.a ≤ x.d ∧ 0 < x.s ∧ x.s ≤ 1

def Covers (b : Bin) (t : ℝ) : Prop := ∀ x ∈ b, x.a ≤ t ∧ t ≤ x.d
def Fits (b : Bin) : Prop := vol b ≤ 1 ∧ ∃ t, Covers b t

inductive Pack : ℕ → Bin → Prop
  | nil : Pack 0 0
  | add {n : ℕ} {s b : Bin} : Fits b → Pack n s → Pack (n+1) (b+s)

def Can (b : Bin) (x : Item) : Prop := vol b + x.s ≤ 1 ∧ ∀ y ∈ b, x.a ≤ y.d
inductive Step (x : Item) : List Bin → List Bin → Prop
  | fresh (l : List Bin) : Step x l ({x} :: l)
  | reuse (p : List Bin) (b : Bin) (q : List Bin) (h : Can b x) :
      Step x (p ++ b :: q) (p ++ (x ::ₘ b) :: q)

structure Online where
  run : List Item → List Bin
  nil : run [] = []
  step : ∀ x xs, Valid (x :: xs) → Step x (run xs) (run (x :: xs))

def cost (A : Online) (xs : List Item) := (A.run xs).length
open Classical in
def opt (xs : List Item) := if h : ∃ n, Pack n (xs : Bin) then Nat.find h else 0
end OBP

namespace OBP
inductive FirstStep (x : Item) : List Bin → List Bin → Prop
  | fresh (l : List Bin) (h : ∀ b ∈ l, ¬Can b x) : FirstStep x l ({x} :: l)
  | reuse (p : List Bin) (b : Bin) (q : List Bin) (h : Can b x) (old : ∀ c ∈ q, ¬Can c x) :
      FirstStep x (p ++ b :: q) (p ++ (x ::ₘ b) :: q)

def IsFF (A : Online) : Prop :=
  ∀ x xs, Valid (x :: xs) → FirstStep x (A.run xs) (A.run (x :: xs))

def Lower : Prop := ∀ (A : Online) (r C : ℝ) (m : ℕ), r < 16/7 →
  ∃ xs : List Item, Valid xs ∧ m ≤ opt xs ∧ r * opt xs + C < cost A xs
def Upper : Prop := (∃ A, IsFF A) ∧ ∀ A, IsFF A → ∀ xs, Valid xs →
  7 * (cost A xs : ℝ) ≤ 16 * (opt xs : ℝ)

@[simp] theorem vol_zero : vol 0 = 0 := by simp [vol]
@[simp] theorem vol_cons (x : Item) (b : Bin) : vol (x ::ₘ b) = x.s + vol b := by simp [vol]
@[simp] theorem vol_singleton (x : Item) : vol {x} = x.s := by simp [vol]
@[simp] theorem vol_add (s b : Bin) : vol (s + b) = vol s + vol b := by simp [vol]
end OBP
