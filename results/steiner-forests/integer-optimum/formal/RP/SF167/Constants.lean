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
/-! Constants for measured purchases and two-period refunds. -/
namespace R67
noncomputable section

def r : ℚ := 33567 / 20000
def p : ℚ := 113190483010542 / 211644244534375
def z : ℚ := 9982723 / 12500000
def u : ℚ := 99654758494729 / 156250000000000
def k : ℚ := 56595241505271 / 156250000000000
def b : ℚ := k / 3
def J : ℚ := 1899732471607431657 / 2116442445343750000
def W : ℚ := 1089709793752102803358979 / 5291106113359375000000000
def C₁ : ℚ := 3919471869015652803358979 / 5291106113359375000000000
def θ : ℚ := 119 / 1000
def ε : ℚ := 1 / 1000000000000
def Δ : ℚ := 1 / 100000000
def B₀ : ℚ := 200000000000200000000 / 1
def δ : ℚ := 1 / 1000000
def depth : ℕ := 34404638728046247189885449
def debit : ℚ := δ / (1 + p * B₀)

def massCap : ℚ := 13 / 10
def refundCap : ℚ := 2000000000002
def quoteCap : ℚ := 36767 / 20000
def activityRate : ℚ := 67726158251 / 100000000000
theorem prices_agree : p * activityRate = k ∧ quoteCap = r + 4/25 ∧ u = z^2 := by
  norm_num [p,activityRate,k,quoteCap,r,u,z]
theorem cap_pos : 0 < massCap := by norm_num [massCap]
theorem ref_pos : 0 < refundCap := by norm_num [refundCap]
theorem caps : refundCap = 2 + 2/ε ∧ p*quoteCap < 1 ∧ 1/2 < p ∧ p < 1 := by
  norm_num [refundCap,ε,p,quoteCap]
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
end R67
