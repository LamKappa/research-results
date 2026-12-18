import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
/-! Exact constants of the sparse named purchase manuscript. -/
namespace R85
noncomputable section

def r : ℚ := 3377 / 2000
def p : ℚ := 25337 / 50000
def z : ℚ := 40347 / 50000
def u : ℚ := 1627880409 / 2500000000
def k : ℚ := 872119591 / 2500000000
def b : ℚ := k / 3
def J : ℚ := 85563049 / 100000000
def W : ℚ := 361030409 / 1250000000
def C₁ : ℚ := 994455409 / 1250000000
def θ : ℚ := 119 / 1000
def ε : ℚ := 1 / 1000000000000
def Δ : ℚ := 1 / 100000
def B₀ : ℚ := 100000
def δ : ℚ := 1 / 50000
def depth : ℕ := 789263126
def debit : ℚ := δ / (1 + p * B₀)

theorem J_eq : J = p * r := by norm_num [J,p,r]
theorem k_eq : k = 1 - u := by norm_num [k,u]
theorem r_pos : 0 < r := by norm_num [r]
theorem p_pos : 0 < p := by norm_num [p]
theorem J_pos : 0 < J := by norm_num [J]
theorem k_pos : 0 < k := by norm_num [k]
theorem b_pos : 0 < b := by norm_num [b, k]
theorem W_pos : 0 < W := by norm_num [W]
theorem δ_pos : 0 < δ := by norm_num [δ]
theorem debit_pos : 0 < debit := by norm_num [debit, δ, p, B₀]
theorem debit_mul : debit * (1+p*B₀) = δ := by norm_num [debit, δ, p, B₀]
theorem horizon : 2 - r ≤ (depth : ℚ) * debit := by
  norm_num [depth, debit, δ, p, B₀, r]

end
end R85
