import Candidate.CurveTransfer
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


theorem zero_nonpos (b : Rat) : commitment 0 0 b 0 0=0 := Rat.zero_mul _

theorem lose_current (c : Current R b H r W) :
    commitment 5 R b 0 r ≤ commitment 0 R b 0 0+r := by
  have p := c.context
  have h0 := forced_leave p.slack p.half (Rat.le_of_lt p.left) p.right (0/R)
  have t := Rat.mul_le_mul_of_nonneg_left h0 (Rat.le_of_lt p.pos)
  rw [Rat.mul_add,Rat.mul_comm R (r/R),p.fraction] at t
  unfold commitment
  rw [show (0:Rat)/R=0 by rw [Rat.div_def,Rat.zero_mul]] at t ⊢
  exact t

theorem smaller_base (c : Current R b H r W) (next : B=delayed b (R-r)) :
    0 ≤ B ∧ B ≤ (R-r)/2 ∧ 0 ≤ b-B ∧ b-B ≤ r/2 ∧
    commitment 0 R b 0 0 ≤ commitment 0 (R-r) B 0 0+2*r := by
  have v := c.valid;have n := c.remaining;have h := c.limited;have k := c.active
  have bounds : 0 ≤ B ∧ B ≤ (R-r)/2 ∧ 0 ≤ b-B ∧ b-B ≤ r/2 := by
    unfold delayed at next;grind
  refine ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,?_⟩
  have m := c.context
  rw [true_zero _ _ m.pos]
  have pos := (bound_zero m.slack m.half).1
  have low := Rat.mul_nonneg (Rat.le_of_lt m.pos) pos
  by_cases empty : R-r=0
  · rw [empty,zero_nonpos];grind
  · have right : 0<R-r := by grind
    let a := b/R
    let z := B/(R-r)
    have left : a*R=b := m.weight
    have used : z*(R-r)=B := Rat.div_mul_cancel (Rat.ne_of_gt right)
    have u : 0 ≤ a := m.slack
    have cap : a ≤ 1/2 := m.half
    have el : z ≤ 1/2 := Rat.le_of_mul_le_mul_right (by rw [used];grind) right
    have scale : a ≤ z := by
      apply Rat.le_of_mul_le_mul_right _ right
      rw [used]
      have w := Rat.mul_nonneg u (Rat.le_of_lt v)
      have q := Rat.mul_le_mul_of_nonneg_right cap (Rat.le_of_lt right)
      unfold delayed at next;grind
    have lip := Rat.mul_le_mul_of_nonneg_left (flat_lip u scale el) (Rat.le_of_lt right)
    have top := Rat.mul_le_mul_of_nonneg_right cap (Rat.le_of_lt v)
    have cut := Rat.mul_nonneg (Rat.le_of_lt v) pos
    rw [true_zero _ _ right]
    change b-R*flat (row 0) a ≤ B-(R-r)*flat (row 0) z+2*r
    change 0 ≤ r*flat (row 0) a at cut
    grind

theorem before_delete (c : Current R b H r W) :
    commitment 5 R b 0 r ≤ commitment 0 (R-r) (delayed b (R-r)) 0 0+100*r := by
  have k := lose_current c
  have q := (smaller_base c rfl).2.2.2.2
  have := c.valid;grind

def holdLimit : Nat := 10^15
def risk (b : Rat) := b/1000000000

theorem truncate (paid : (holdLimit:Rat)*r/10000 ≤ b) :
    100*r ≤ risk b := by
  have eq : (holdLimit:Rat)=1000000000000000 := by decide +kernel
  rw [eq] at paid;unfold risk;grind

end OnlineRTSP.Listing
