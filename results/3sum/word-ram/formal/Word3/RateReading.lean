import Word3.Contract
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-! Read the exact power bounds as real powers for every n ≥ 1.
All constants are independent of the input and of its size. -/
set_option autoImplicit false
namespace Word3

theorem word_width (n d : ℕ) :
    limit n d ≤ 2^(((n+2).log2+1)*d) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_lt (by omega : n+2 ≠ 0) |>.mp (Nat.lt_add_one _)).le d

noncomputable def factor (c p q : ℕ) : ℝ := ((c:ℝ)+1)*3^((p:ℝ)/q)

theorem factor_pos (c p q : ℕ) : 0 < factor c p q := by
  unfold factor
  positivity

theorem power_read {t n c p q : ℕ} (h : t^q ≤ c*(n+2)^p) (hq : 0 < q) (hn : 0 < n) :
    (t:ℝ) ≤ factor c p q * (n:ℝ)^((p:ℝ)/q) := by
  have hc : c ≤ (c+1)^q := (Nat.le_succ c).trans (Nat.le_self_pow hq.ne' _)
  have hint := h.trans (Nat.mul_le_mul_right _ hc)
  have hr : (t:ℝ)^q ≤ ((c:ℝ)+1)^q*((n:ℝ)+2)^p := by exact_mod_cast hint
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hb : (t:ℝ) ≤ ((c:ℝ)+1)*((n:ℝ)+2)^((p:ℝ)/q) := by
    apply le_of_pow_le_pow_left₀ hq.ne' (by positivity)
    rw [mul_pow,←Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n+2),
      div_mul_cancel₀ _ hq',Real.rpow_natCast]
    exact hr
  have e : (n:ℝ)+2 ≤ 3*(n:ℝ) := by exact_mod_cast (show n+2 ≤ 3*n by omega)
  have r := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ n+2) e
    (by positivity : (0:ℝ) ≤ (p:ℝ)/q)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)] at r
  unfold factor
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left r (by positivity))

end Word3
