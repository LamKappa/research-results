import RP.SF165.Rate.LocalStrategy
import RP.SF165.Rate.ActionCosts

namespace R65.Rate
open Cfg Finset
variable {k : Kind} {s f p q : ℚ} {miss : Bool} {z : Index → Action}

/-- The closed-domain cover also works on the overlap of two kinds. -/
theorem Atlas.response_on (A : Atlas) (hv : Valid k s f) (miss : Bool)
    (hp : 0 ≤ p) (hm : p ≤ q) (hq : q ≤ 1) :
    Response k s f miss p q ((A.profile hv miss).act) := by
  obtain ⟨u,v,a,b,c,d,e⟩ := (A.profile hv miss).posterior hp hm hq
  exact ⟨A.paid hv miss,u,v,a,b,c,d,e⟩

namespace Response
variable (h : Response k s f miss p q z)
include h

theorem sender :
    (∑ j, prob p q j * bit (z j).send) = if miss then 0 else ramp p := by
  have he (j) := (h.paid j).authorize.2.2.2.2.2.2.1
  cases miss
  · simp only [he,Bool.not_false,Bool.true_and,Bool.false_eq_true,ite_false]
    exact h.sendB
  simp [he,bit]

theorem cap (hc : k.cap = true) :
    (∑ j, prob p q j * (z j).v) = 0 := by
  apply sum_eq_zero
  exact fun j _ => by rw [(h.paid j).range.2.2.2.1 hc,mul_zero]

theorem guaranteed (hn : miss = false) (hl : k.low = true) :
    floorv ≤ ∑ j, prob p q j * (z j).v := by
  calc
    _ = ∑ j, prob p q j * floorv := by rw [← sum_mul,h.total,one_mul]
    _ ≤ _ := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        ((h.paid j).range.2.2.2.2.2.1 hn (by simp [Signal.eligible,hl])) (h.nonneg j)

theorem high_notice (hn : miss = false) (he : k = .high) :
    ramp q*floorv ≤ ∑ j, prob p q j * (z j).v := by
  rw [← h.notify,sum_mul]
  apply sum_le_sum
  intro j _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (h.nonneg j)
  cases hv : (z j).notify
  · rw [bit,ite_eq_right (by decide : ¬false=true),zero_mul]
    exact (h.paid j).range.1.trans (h.paid j).range.2.1
  rw [bit,ite_eq_left rfl,one_mul]
  exact (h.paid j).range.2.2.2.2.2.1 hn (by simp [Signal.eligible,he,hv])

theorem promise_bound (F : Action → ℚ) (hf : ∀ j, -5 ≤ F (z j) ∧ F (z j) ≤ 5) :
    -5 ≤ (∑ j, prob p q j * F (z j)) ∧ (∑ j, prob p q j * F (z j)) ≤ 5 := by
  constructor
  · calc
      _ = ∑ j, prob p q j * (-5) := by rw [← sum_mul,h.total,one_mul]
      _ ≤ _ := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hf j).1 (h.nonneg j)
  calc
    _ ≤ ∑ j, prob p q j * 5 := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hf j).2 (h.nonneg j)
    _ = _ := by rw [← sum_mul,h.total,one_mul]

end Response
end R65.Rate
