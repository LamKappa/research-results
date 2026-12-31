import BOne.InColdStart
import BOne.ShapeCompat

/-! The common rounded size. The permanent scratch and prepared
dictionaries occupy at most one block after a fixed cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 7000
noncomputable section
namespace BOne.Size.Fits
open Word3.Ram Seven
variable {p m s q n : ℕ} (h : BOne.Size.Fits p m s q n)
include h

theorem enough : n ≤ level p m s ^ unit := h.lower_grid
theorem zbig : 100000000 ≤ level p m s := by
  have hi := h.width
  have w := h.mpos
  have l := h.spos
  have he : 27 ≤ length p m*s :=
    (show 27 ≤ digits p by omega).trans
      ((Nat.le_mul_of_pos_left _ w).trans (Nat.le_mul_of_pos_right _ l))
  exact (by decide : 100000000 ≤ (2:ℕ)^27).trans (Nat.pow_le_pow_right (by decide) he)

theorem fits_square {i : ℕ} (hi : i ≤ (unit-2)*2) :
    level p m s ^ i ≤ (n+2)^2 := by
  apply (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.level_gt) hi).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left (h.upper_grid.trans (Nat.le_add_right _ _)) _

theorem charge {i A t : ℕ} (b : t ≤ A*level p m s^i) (k : ℕ) :
    Word3.Ram.charge n t k ≤ ((A+1)*logCost k)*level p m s^(i+1) := by
  have ha : t+1 ≤ (A+1)*level p m s^i := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add b (Nat.one_le_pow _ _ (Nat.zero_lt_of_lt h.level_gt))
  apply (Nat.mul_le_mul ha (h.width_le k)).trans_eq
  rw [pow_succ,mul_mul_mul_comm]

end BOne.Size.Fits

namespace BOne.Setup.Data
open BOne.Size
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Rig κ p m k} (x : Data T w)

theorem fitted : Fits p m x.copies invSlack x.n := x.physical.input.size
theorem zbig : 100000000 ≤ x.z := x.fitted.zbig
theorem positive : 0 < x.z := Nat.zero_lt_of_lt x.fitted.level_gt

theorem carries : 2^x.dim ≤ x.z :=
  x.fitted.carry_le (r:=digitCost) rfl x.physical.input.small constants.2.2.1

theorem tiny : x.z ≤ x.n :=
  (Nat.le_self_pow (by decide : Seven.unit-2 ≠ 0) _).trans x.fitted.upper_grid

end BOne.Setup.Data
