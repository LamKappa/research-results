import BOne.GridRunStandalone
import Word3.RateReading

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! Input, scratch initialization and final readout are explicitly
charged. This is the same logarithmic estimate as in Size.Fits, now
applied at N instead of the original integer-list capacity. -/
variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}
open Emitter
namespace Grid
variable {A : Size.Plan T}
variable (x : Grid A w)

theorem input_digits : Ram.bits x.N ≤ (x.base.log2+1)*(unit+2) := by
  let z := x.base
  have hz : 2 ≤ z := (by decide : 2 ≤ 100).trans x.high
  have h1 : 2 ≤ z^unit := hz.trans (Nat.le_self_pow (by decide : unit ≠ 0) z)
  have h2 : x.N+2 ≤ z^(unit+1) := by
    rw [pow_succ]
    have h : x.N ≤ z^unit := x.range.2
    have e := Nat.mul_le_mul_left (z^unit) hz
    omega
  have h3 : z < 2^(z.log2+1) := (Nat.log2_lt (by omega : z ≠ 0)).mp (by omega)
  have h4 := h2.trans_lt (Nat.pow_lt_pow_left h3 (by decide : unit+1 ≠ 0))
  rw [←pow_mul,←Nat.log2_lt (by omega : x.N+2 ≠ 0)] at h4
  change (x.N+2).log2+2 ≤ (z.log2+1)*(unit+2)
  rw [show unit+2=(unit+1)+1 by rfl,Nat.mul_succ]
  omega

theorem log_fee (k : ℕ) : Ram.bits x.N ^ k ≤ Size.logCost k * x.base := by
  let z := x.base
  have hp : 1 < z := (by decide : 1 < 100).trans_le x.high
  have a : (z.log2+1)^k ≤ (Rank.powerCut k+1)^k*z := by
    by_cases he : Rank.powerCut k ≤ z.log2
    · have h₁ := (Rank.small_power _ _ he).trans ((Nat.le_log2 (by omega : z ≠ 0)).mp le_rfl)
      have h₂ : z ≤ (Rank.powerCut k+1)^k*z := Nat.le_mul_of_pos_left z (Nat.pow_pos (by omega))
      omega
    exact (Nat.pow_le_pow_left (by omega : z.log2+1 ≤ Rank.powerCut k+1) k).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hv := Nat.pow_le_pow_left x.input_digits k
  rw [mul_pow] at hv
  exact (hv.trans (Nat.mul_le_mul_right _ a)).trans_eq (mul_right_comm _ _ _)

theorem steps {t k : ℕ} (ht : t ≤ Ram.charge x.N x.budget k) :
    t ≤ 2*Size.logCost k*x.base^(timeBits+6) := by
  have h : x.budget+1 ≤ 2*x.base^(timeBits+5) := by
    rw [budget,two_mul]
    exact Nat.add_le_add le_rfl (Nat.one_le_pow _ _ x.bpos)
  refine ht.trans ((Nat.mul_le_mul h (x.log_fee k)).trans_eq ?_)
  rw [pow_succ _ (timeBits+5),mul_mul_mul_comm]

def cost (p m s S t : ℕ) [Fact p.Prime] :=
  t + 16*(lane p m s + S + Emitter.card p m s + 1)

def coefficient (k : ℕ) := 2*Size.logCost k+224

theorem paid {t k : ℕ} (ht : t ≤ Ram.charge x.N x.budget k) :
    cost p m x.reps x.words t ≤ coefficient k * x.base^(timeBits+6) := by
  have h := x.steps ht
  have ho := x.output_le
  have hl := x.covered
  have hc := x.budget_large
  have hr : 1 ≤ x.base^(timeBits+6) := Nat.one_le_pow _ _ x.bpos
  change t+16*(8*x.N+1+(x.N+x.room)+Emitter.card p m x.reps+1) ≤ _
  rw [coefficient,add_mul]
  omega

theorem transfer {z N n M C j a b : ℕ} (h : M ≤ C*z^j)
    (hz : 0 < z) (hn : z^n ≤ N) (hr : j*b ≤ n*a) (h0 : 0 < b) :
    (M:ℝ) ≤ factor (C^b) a b*(N:ℝ)^((a:ℝ)/b) := by
  refine power_read ?_ h0 ((Nat.pow_pos hz).trans_le hn)
  apply (Nat.pow_le_pow_left h b).trans
  rw [mul_pow,←pow_mul]
  apply Nat.mul_le_mul_left
  refine (Nat.pow_le_pow_right hz hr).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left (hn.trans (Nat.le_add_right ..)) _

end Grid

end BOne.GridLemma
