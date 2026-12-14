module

public import RealT4.Index
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range

@[expose] public section

/-! Real 3SUM. Dyadic word sizes and costs. -/
namespace RealT4
def bits (n : ℕ) := n.log2 + 1
theorem fits_bits (n : ℕ) : n < 2 ^ bits n := Nat.lt_log2_self
theorem bits_pos (n : ℕ) : 0 < bits n := Nat.succ_pos _
theorem bits_small (n : ℕ) : 2 ^ bits n ≤ 2 * (n+1) := by
  by_cases h : n = 0
  · subst n; decide
  rw [bits, pow_succ, Nat.log2_eq_log_two]
  have := Nat.pow_log_le_self 2 h
  omega
theorem bits_mono {a b : ℕ} (h : a ≤ b) : bits a ≤ bits b := by
  unfold bits
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.succ_le_succ (Nat.log_mono_right h)

end RealT4
