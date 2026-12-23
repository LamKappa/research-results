import Candidate.LargeSide
import Candidate.LiveAmount
import Candidate.DatedChecks
import Candidate.HeadDrift
namespace OnlineRTSP.HeadRule
open Bernstein Listing
open Deterministic hiding Pack

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

theorem offer_selected (e : choose p X k G w=some j) :
    j∈axes ∧ goal p X≤G+proposal j (1-X) (remaining p (step p X) k) w :=
  by
    unfold choose at e
    have u := List.find?_some e
    exact ⟨List.mem_of_find?_eq_some e,of_decide_eq_true u⟩

theorem reduction_eq (pos : 0<Y) (nn : 0≤b) :
    let q := reduction Y b
    0≤q ∧ q≤1/2 ∧ q*Y=delayed b Y ∧ idle Y b=b-delayed b Y := by
  have q := Rat.div_mul_cancel (a:=b) (Rat.ne_of_gt pos)
  have a : 0≤b/Y := Rat.le_of_mul_le_mul_right (by rw [q,Rat.zero_mul];exact nn) pos
  have h := Enclose.min_times (b/Y) (1/2) (Rat.le_of_lt pos)
  rw [q] at h
  dsimp only [reduction,delayed,idle]
  rw [h,show 1/2*Y=Y/2 by grind]
  refine ⟨?_,?_,rfl,?_⟩
  · rw [Rat.min_def];split
    · exact a
    · decide +kernel
  · rw [Rat.min_def];split <;> grind
  · rw [Rat.min_def];split <;> grind

theorem offers_as_carry (pos : 0<Y) (nn : 0≤b) (j : Nat) (w : Rat) :
    proposal j Y b w=carryPrice j (reduction Y b) b Y+slopeOf j (reduction Y b)*w := by
  have ⟨_,_,e,v⟩ := reduction_eq pos nn
  dsimp only [proposal,carryPrice,slopeOf]
  split <;> grind

theorem accepted_rate (pos : 0<Y) (nn : 0≤b) (h : j∈axes) :
    Permitted j (reduction Y b) b Y := by
  obtain ⟨p,q,v,_⟩ := reduction_eq pos nn
  rcases (axis j).mp h with a|a
  · exact .inr ⟨a,p,q,v⟩
  · exact .inl a

theorem delay_scale (pos : 0<R) (b Y : Rat) :
    delayed b Y*R=delayed (b*R) (Y*R) := by
  rw [delayed,delayed,Enclose.min_times b (Y/2) (Rat.le_of_lt pos)]
  rw [show Y/2*R=Y*R/2 by grind]

theorem on_sale (w0 : 0≤b) (pos : 0<R) (mass : 0<Y)
    (time : b*R≤H) (rest : Y*R=T) (cash : b*R=D) (bill : w*R=W)
    (hit : j∈axes) (pay : goal p X≤G+proposal j Y b w) (v : Rat) :
    R*goal p X-risk H ≤ R*G+
      nextBill (locked j) T (delayed D T) (balance W D T) v := by
  have l : 0≤T := by rw [←rest];exact Rat.mul_nonneg (Rat.le_of_lt mass) (Rat.le_of_lt pos)
  have q : 0≤D := by rw [←cash];exact Rat.mul_nonneg w0 (Rat.le_of_lt pos)
  have j0 : j≤4 ∨ j=6 ∨ j=7 := by rw [axis,baseIndex] at hit;omega
  have small := (clip_box l q W).2.1
  have v0 := into_next l q j0 W v
  have current := accepted_rate mass w0 hit
  have fees := reserve_paid current pos (by rwa [rest]) W rest cash (by rw [delay_scale pos,cash,rest])
  rw [offers_as_carry mass w0] at pay
  have income := Rat.mul_le_mul_of_nonneg_left pay (Rat.le_of_lt pos)
  have scaled := congrArg (fun x => slopeOf j (reduction Y b)*x) bill
  unfold risk at *
  grind

theorem done_now (pp : goal p X≤G) (pos : 0<R) (rem : 0≤H) (T v : Rat) :
    R*goal p X-risk H ≤ R*G + nextBill true T 0 0 v := by
  have paid := Rat.mul_le_mul_of_nonneg_left pp (Rat.le_of_lt pos)
  have n : 0≤Listing.amount true 0 T 0 0 v := by
    rw [Listing.amount];split
    · exact Rat.le_refl
    · rw [ite_eq_left rfl,blanket];grind
  rw [first_charge];unfold risk;grind

end OnlineRTSP.HeadRule

