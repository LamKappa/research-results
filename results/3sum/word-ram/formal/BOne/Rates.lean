import BOne.DigitBudget
import Word3.Growth

/-! A fixed number of factors polynomial in the bit count, together
with all carries. This does not estimate the cost of an arbitrary
program. The inequalities are intended for the explicit loop counts. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace BOne.Size
open Word3 Seven

def logCost (k : ℕ) := (Rank.powerCut k+1)^k * (unit+2)^k
def charge (n d a k : ℕ) := a*2^d*Ram.bits n^k
def gridTime := timeBits+8
def gridSpace := memBits+8
def billTime := gridTime+2
def billSpace := gridSpace+2

theorem both_rates :
    unit ≤ billTime ∧ billSpace ≤ billTime ∧
    billTime * 1000000 ≤ (unit-2)*1815797 ∧
    billSpace * 1000000 ≤ (unit-2)*1628824 ∧
    billTime * 10000 ≤ (unit-2)*18158 ∧
    billSpace * 100000 ≤ (unit-2)*162883 := by decide

namespace Fits
variable {p m s q n d B r κ : ℕ} (h : Fits p m s q n)
include h

theorem digits_le : Ram.bits n ≤ ((level p m s).log2+1)*(unit+2) := by
  let z := level p m s
  have h₀ : 2 ≤ z := h.level_gt
  have hu : 2 ≤ z^unit := h₀.trans (Nat.le_self_pow (by decide : unit ≠ 0) z)
  have hv : n+2 ≤ z^(unit+1) := by
    rw [pow_succ]
    have hv : n ≤ z^unit := h.lower_grid
    have e := Nat.mul_le_mul_left (z^unit) h₀
    omega
  have h₁ : z < 2^(z.log2+1) := (Nat.log2_lt (by omega : z ≠ 0)).mp (by omega)
  have h₂ := hv.trans_lt (Nat.pow_lt_pow_left h₁ (by decide : unit+1 ≠ 0))
  rw [←pow_mul,←Nat.log2_lt (by omega : n+2 ≠ 0)] at h₂
  change (n+2).log2+2 ≤ (z.log2+1)*(unit+2)
  rw [show unit+2=(unit+1)+1 by rfl,Nat.mul_succ]
  omega

theorem width_le (k : ℕ) : Ram.bits n ^ k ≤ logCost k * level p m s := by
  let z := level p m s
  have hp : 1 < z := h.level_gt
  have a : (z.log2+1)^k ≤ (Rank.powerCut k+1)^k*z := by
    by_cases he : Rank.powerCut k ≤ z.log2
    · have h₁ := (Rank.small_power _ _ he).trans ((Nat.le_log2 (by omega : z ≠ 0)).mp le_rfl)
      have h₂ : z ≤ (Rank.powerCut k+1)^k*z := Nat.le_mul_of_pos_left z (Nat.pow_pos (by omega))
      omega
    exact (Nat.pow_le_pow_left (by omega : z.log2+1 ≤ Rank.powerCut k+1) k).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hv := Nat.pow_le_pow_left h.digits_le k
  rw [mul_pow] at hv
  exact (hv.trans (Nat.mul_le_mul_right _ a)).trans_eq (mul_right_comm _ _ _)

theorem taxes {a i C : ℕ} (hb : B = radix κ r) (hd : B^d ≤ 4*n^κ) (hr : unit ≤ r)
    (ha : a ≤ C*level p m s^i) (k : ℕ) :
    charge n d a k ≤ C*logCost k*level p m s^(i+2) := by
  have hw := h.width_le k
  have hv := h.carry_le hb hd hr
  apply (Nat.mul_le_mul (Nat.mul_le_mul ha hv) hw).trans_eq
  rw [pow_succ,pow_succ]
  ring

theorem steps_bound : s ≤ (n+2).log2+1 := by
  have e : 2^s ≤ level p m s := Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (length_pos h.prime.one_lt h.mpos))
  have f : level p m s ≤ n :=
    (Nat.le_self_pow (by decide : unit-2 ≠ 0) _).trans h.upper_grid
  exact le_trans ((Nat.le_log2 (by omega : n+2 ≠ 0)).mpr
    ((e.trans f).trans (Nat.le_add_right _ _))) (Nat.le_add_right _ _)
end Fits
end BOne.Size
