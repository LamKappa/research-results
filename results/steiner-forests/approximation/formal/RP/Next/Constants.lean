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
/-! Exact constants of the single-table banded manuscript. -/
namespace RN
noncomputable section

def r : ℚ := 16947 / 10000
def p : ℚ := 493 / 1000
def z : ℚ := 16239 / 20000
def u : ℚ := 263705121 / 400000000
def k : ℚ := 136294879 / 400000000
def b : ℚ := k / 3
def J : ℚ := 8354871 / 10000000
def W : ℚ := 66505121 / 200000000
def C₁ : ℚ := 165105121 / 200000000
def θ : ℚ := 57 / 125
def ε : ℚ := 1 / 100000000
def Δ : ℚ := 1 / 100000
def B₀ : ℚ := 1000000
def δ : ℚ := 1 / 100000
def depth : ℕ := 15051320531
def debit : ℚ := δ / (1 + p * B₀)

def trimRate : ℚ := 18/1000
def keepPart : ℚ := θ-trimRate

theorem constants : u = z^2 ∧ k = 1-u ∧ J = p*r ∧ W = 2*u-2*p ∧ C₁ = 2*u-p ∧
    W < k ∧ J > p+k ∧ J^2/(J-p-k) < 512 ∧ C₁ > 3*b+1/1000 ∧
    C₁ ≥ 2*θ*p ∧ 2*θ ≥ 1-θ ∧
    (1+ε)*(43/100) ≤ 2*(1-ε)^2*(θ-18/1000)*p := by
  norm_num [u, z, k, J, p, r, W, C₁, b, θ, ε]

theorem J_eq : J = p * r := constants.2.2.1
theorem k_eq : k = 1 - u := constants.2.1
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

theorem h11_numeric :
    2*u + 2*(1-z)/(1-Δ) + (9/100000)*k + 240*ε + J*r/B₀ + 2/100000
      = 16946669014468908923663 / 9999900000000000000000 ∧
    16946669014468908923663 / 9999900000000000000000 ≤ r - δ := by
  norm_num [u, z, Δ, k, ε, J, r, B₀, δ]

/-- Lower limit only on three simultaneous scalar accounting requirements. -/
theorem budget_barrier {t a ρ : ℚ} (_ht : 0 ≤ t) (ha : 0 ≤ a)
    (stop : 2*t^2 + 2 - 2*t ≤ ρ)
    (single : a + (1-t^2) ≤ ρ*a)
    (dbl : 1-t^2 ≤ 2*t^2 - 2*a) : 16949/10000 < ρ := by
  by_contra! h
  have h₁ : t < 81218/100000 := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ t+81218/100000-1 by linarith)]
  have h₂ : t^2 < 65964/100000 := by
    nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < 81218/100000+t by linarith only [_ht])]
  linarith [mul_le_mul_of_nonneg_right h ha]

end
end RN
