import OBP.Model

/-! Theorem 7. The promise restricts the input, not the competitors.
A policy need only take legal steps on prefixes satisfying its own cap. -/
noncomputable section
namespace OBP.Param

def Input (η : ℝ) (xs : List Item) : Prop :=
  Valid xs ∧ ∀ x ∈ xs, x.s ≤ η

structure Policy (η : ℝ) where
  run : List Item → List Bin
  nil : run [] = []
  step : ∀ x xs, Input η (x :: xs) → Step x (run xs) (run (x :: xs))

def Policy.count {η : ℝ} (A : Policy η) (xs : List Item) : ℕ := (A.run xs).length

def Policy.First {η : ℝ} (A : Policy η) : Prop :=
  ∀ x xs, Input η (x :: xs) → FirstStep x (A.run xs) (A.run (x :: xs))

def Policy.bound {η : ℝ} (A : Policy η) (p C : ℝ) : Prop :=
  ∀ xs, Input η xs → (A.count xs : ℝ) ≤ p * opt xs + C

def Band (r : ℕ) (η : ℝ) : Prop :=
  3 ≤ r ∧ 1 / ((r : ℝ) + 1) < η ∧ η ≤ 1 / (r : ℝ)

def ratio (r : ℕ) : ℝ := 2 + (r : ℝ) / ((r : ℝ)^2 + r + 1)

def Curve (η R : ℝ) : Prop :=
  (1/3 < η ∧ R = 16/7) ∨ ∃ r : ℕ, Band r η ∧ R = ratio r

def Lower (η R : ℝ) : Prop :=
  ∀ (A : Policy η) (p C : ℝ) (m : ℕ), p < R →
    ∃ xs, Input η xs ∧ m ≤ opt xs ∧ p * opt xs + C < A.count xs

def Upper (η R : ℝ) : Prop :=
  (∃ A : Policy η, A.First) ∧
  ∀ A : Policy η, A.First → ∀ xs, Input η xs →
    (A.count xs : ℝ) ≤ opt xs + (R - 1) * vol (xs : Bin)

structure Exact (η R : ℝ) : Prop where
  upper : Upper η R
  lower : Lower η R
  absolute : ∀ p, (∃ A : Policy η, A.bound p 0) ↔ R ≤ p
  asymptotic : ∀ p, (∃ (A : Policy η) (C : ℝ), A.bound p C) ↔ R ≤ p
  first : ∀ A : Policy η, A.First → ∀ p,
    (A.bound p 0 ↔ R ≤ p) ∧ ((∃ C, A.bound p C) ↔ R ≤ p)

def Classification : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 → (∃! R, Curve η R) ∧ ∀ R, Curve η R → Exact η R

end OBP.Param
