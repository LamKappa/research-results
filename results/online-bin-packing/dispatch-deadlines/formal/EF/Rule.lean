import OBP.Basic

/-! Earliest-Fit compares a bin's deadlines before placement.
Any tie-breaking among the eligible minima is allowed. -/
namespace OBP.EF

def Before (b c : Bin) : Prop := ∀ y ∈ c, ∃ z ∈ b, z.d ≤ y.d

inductive Move (x : Item) : List Bin → List Bin → Prop
  | fresh (l : List Bin) (h : ∀ b ∈ l, ¬ Can b x) : Move x l ({x} :: l)
  | reuse (p : List Bin) (b : Bin) (q : List Bin) (hc : Can b x)
      (he : ∀ c ∈ p ++ b :: q, Can c x → Before b c) :
      Move x (p ++ b :: q) (p ++ (x ::ₘ b) :: q)

def IsEF (A : Online) : Prop :=
  ∀ x xs, Valid (x :: xs) → Move x (A.run xs) (A.run (x :: xs))

def Upper : Prop := ∀ A : Online, IsEF A → ∀ xs : List Item, Valid xs →
  3 * (cost A xs : ℝ) ≤ 3 * opt xs + 4 * vol (xs : Bin)

def Lower : Prop := ∀ n : ℕ, 2 ≤ n → ∃ xs : List Item, Valid xs ∧
  opt xs = 3*n+1 ∧ ∀ A, IsEF A → cost A xs = 7*n+1

def Sharp : Prop := (∃ A, IsEF A) ∧ ∀ A, IsEF A →
  (∀ xs, Valid xs → 3 * (cost A xs : ℝ) ≤ 7 * opt xs) ∧
  ∀ (r C : ℝ) (m : ℕ), r < 7/3 → ∃ xs,
    Valid xs ∧ m ≤ opt xs ∧ r * (opt xs : ℝ) + C < cost A xs

end OBP.EF
