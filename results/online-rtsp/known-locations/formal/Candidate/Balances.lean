import Candidate.HoldChord
import Candidate.AdjustedRing
namespace OnlineRTSP.Listing
variable {R b H r W p h X w q E B S : Rat}


def splitPrice (W r : Rat) := min W r/r

structure Current (R b H r W : Rat) : Prop where
  valid : 0 < r
  active : r ≤ R
  remaining : 0 ≤ b
  limited : b ≤ R/2
  credit : 0 ≤ H
  bills : 0 ≤ W

structure Ratios (R b H r W p h X w : Rat) : Prop where
  pos : 0 < R
  weight : p*R=b
  prev : h*R=H
  fraction : X*R=r
  cap : w*r=min W r
  slack : 0 ≤ p
  half : p ≤ 1/2
  left : 0 < X
  right : X ≤ 1
  low : 0 ≤ w
  high : w ≤ 1
  saved : 0 ≤ h

theorem Current.context (u : Current R b H r W) :
    Ratios R b H r W (b/R) (H/R) (r/R) (splitPrice W r) := by
  have ⟨a,b0,c,d,e,f⟩ := u
  have pos : 0 < R := by grind
  have ratio (x : Rat) := Rat.div_mul_cancel (a:=x) (Rat.ne_of_gt pos)
  obtain ⟨v,w,z⟩ := Refill.measured_ratio a f
  refine ⟨pos,ratio _,ratio _,ratio _,z,?_,?_,?_,?_,v,w,?_⟩
  · apply Rat.le_of_mul_le_mul_right _ pos;rw [ratio,Rat.zero_mul];exact c
  · apply Rat.le_of_mul_le_mul_right _ pos;rw [ratio];grind
  · have t := ratio r
    by_cases k : r/R ≤ 0
    · have := Rat.mul_le_mul_of_nonneg_right k (Rat.le_of_lt pos);grind
    · grind
  · apply Rat.le_of_mul_le_mul_right _ pos;rw [ratio,Rat.one_mul];exact b0
  · apply Rat.le_of_mul_le_mul_right _ pos;rw [ratio,Rat.zero_mul];exact e

theorem Ratios.take (u : Ratios R b H r W p h X w) (funded : q*X ≤ p) : q*r ≤ b := by
  have k := Rat.mul_le_mul_of_nonneg_right funded (Rat.le_of_lt u.pos)
  rw [u.weight,Rat.mul_assoc,u.fraction] at k;exact k

theorem Ratios.saved_part (u : Ratios R b H r W p h X w) (q : Rat) :
    savedPart X q w*R=Refill.saving q r W := by
  have k := Rat.mul_pos u.left u.pos
  rw [u.fraction] at k
  have v := congrArg (fun x => Refill.rate q*x) u.cap
  have f : (q-Refill.rate q*w)*r=q*r-Refill.rate q*min W r := by grind
  rw [savedPart,Refill.saving,Rat.mul_comm _ R,←Rat.mul_assoc,Rat.mul_comm R,u.fraction]
  by_cases hi : 0 ≤ q-Refill.rate q*w
  · have := Rat.mul_nonneg hi (Rat.le_of_lt k)
    rw [show max 0 (q-Refill.rate q*w)=q-Refill.rate q*w by grind,Rat.mul_comm];grind
  · have t := Rat.mul_le_mul_of_nonneg_right (show q-Refill.rate q*w ≤ 0 by grind) (Rat.le_of_lt k)
    rw [show max 0 (q-Refill.rate q*w)=0 by grind,Rat.mul_zero];grind

theorem budget_after (cur : Current R b H r W) (nn : 0 ≤ q) (lim : q ≤ 1)
    (afford : q*r ≤ b) (act : E=Refill.saving q r W) :
    0 ≤ E ∧ E ≤ q*r ∧ q*r ≤ r ∧ 0 < R-E ∧ 0 ≤ b-q*r ∧ b-q*r ≤ (R-E)/2 := by
  have ⟨u,v,c⟩ := Refill.saving_bounds nn lim (Rat.le_of_lt cur.valid) cur.bills
  have := cur.valid;have := cur.active;have := cur.limited
  grind

theorem after_fraction (pos : 0 < R-S) (r : p*R=b) (c : q*R=B) (f : E*R=S) :
    (p-q)/(1-E)=(b-B)/(R-S) := by
  have n : 1-E≠0 := by
    intro z
    have e : E=1 := by grind
    rw [e,Rat.one_mul] at f;grind
  have u := Rat.div_mul_cancel (a:=p-q) n
  have h := congrArg (fun y => y*R) u
  have eq : ((p-q)/(1-E))*(R-S)=b-B := by rw [←f,←r,←c];grind
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ pos <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos),eq] <;> exact Rat.le_refl

end OnlineRTSP.Listing
