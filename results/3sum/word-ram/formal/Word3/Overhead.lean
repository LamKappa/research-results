import Word3.Growth
import Word3.Schedule
import Word3.Linear

/-! A fixed polynomial in the bit width costs at most one more power of
the rounded scale, uniformly over the task's small and large cutoffs. -/
set_option autoImplicit false
namespace Word3.Scale
variable {u n z : ℕ}

def factor (j : ℕ) := (Rank.powerCut j+1)^j * (reserve+2)^j

theorem Fits.digits (hf : Fits u n z) :
    Ram.bits n ≤ (z.log2+1)*(reserve+2) := by
  have hp := hf.positive
  have hz : 2 ≤ z^reserve := Nat.le_trans hp (Nat.le_self_pow (by decide : reserve ≠ 0) z)
  have a : n+2 ≤ z^(reserve+1) := by
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (z^reserve) hp
    have m := hf.enough
    omega
  have h₁ : z < 2^(z.log2+1) := (Nat.log2_lt (by omega : z ≠ 0)).mp (by omega)
  have h₂ := a.trans_lt (Nat.pow_lt_pow_left h₁ (by decide : reserve+1 ≠ 0))
  rw [←pow_mul,←Nat.log2_lt (by omega : n+2 ≠ 0)] at h₂
  rw [show reserve+2=(reserve+1)+1 by rfl,Nat.mul_succ]
  unfold Ram.bits
  omega

theorem Fits.width (hf : Fits u n z) (j : ℕ) :
    Ram.bits n ^ j ≤ factor j*z := by
  have hp := hf.positive
  have h : (z.log2+1)^j ≤ (Rank.powerCut j+1)^j*z := by
    by_cases h : Rank.powerCut j ≤ z.log2
    · have h₁ := (Rank.small_power _ _ h).trans ((Nat.le_log2 (by omega : z≠0)).mp le_rfl)
      have h₂ : z ≤ (Rank.powerCut j+1)^j*z := Nat.le_mul_of_pos_left z (Nat.pow_pos (by omega))
      omega
    · exact (Nat.pow_le_pow_left (by omega : z.log2+1 ≤ Rank.powerCut j+1) j).trans
        (Nat.le_mul_of_pos_right _ (by omega))
  have hv := Nat.pow_le_pow_left hf.digits j
  rw [mul_pow] at hv
  exact (hv.trans (Nat.mul_le_mul_right _ h)).trans_eq (mul_right_comm _ _ _)

theorem Fits.charge {i A t : ℕ} (hf : Fits u n z) (h : t ≤ A*z^i) (k : ℕ) :
    Ram.charge n t k ≤ ((A+1)*factor k)*z^(i+1) := by
  have ht : t+1 ≤ (A+1)*z^i := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add h (Nat.one_le_pow _ _ (Nat.zero_lt_of_lt hf.positive))
  apply (Nat.mul_le_mul ht (hf.width k)).trans_eq
  rw [pow_succ,mul_mul_mul_comm]

end Word3.Scale
