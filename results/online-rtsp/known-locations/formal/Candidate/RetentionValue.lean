import Candidate.Balances
import Candidate.ReadPayment
namespace OnlineRTSP.Listing
variable {R b H r W p h X w q E B S : Rat}


def commitment (i : Nat) (R b H r : Rat) := R*guarantee i (b/R) (H/R) (r/R)

theorem carried (s : Ratios R b H r W p h X w) (paid : E*R=S) (room : 0 < R-S) (q : Rat) :
    R*retainedValue p X (q*X) E=S+commitment 5 (R-S) (b-q*r) 0 (r-S) := by
  have rate : q*X*R=q*r := by rw [Rat.mul_assoc,s.fraction]
  have a := after_fraction room s.weight rate paid
  have f := after_fraction room s.fraction paid paid
  rw [retainedValue,a,f,commitment,show (0:Rat)/(R-S)=0 by rw [Rat.div_def,Rat.zero_mul]]
  have m : R*(1-E)=R-S := by grind
  rw [Rat.mul_add,←Rat.mul_assoc R (1-E),m,Rat.mul_comm R E,paid]

theorem hold_paid (cur : Current R b H r W) (pos : 0 < q) (lim : q ≤ 1)
    (afford : q*(r/R) ≤ b/R)
    (route : afterLoss (b/R) (r/R) (q*(r/R)) ≤ initialLoss (b/R) (r/R) (q*(r/R)))
    (act : S=Refill.saving q r W) :
    R*chordQuote (b/R) (r/R) q (splitPrice W r) ≤
      S+commitment 5 (R-S) (b-q*r) 0 (r-S) := by
  have s := cur.context
  have k := budget_after cur (Rat.le_of_lt pos) lim (s.take afford) act
  have low := offer_chord _ _ _ _ (Rat.le_of_lt s.left) s.right pos lim s.low
    (Rat.le_trans afford s.half) route
  have eq := carried s ((s.saved_part q).trans act.symm) k.2.2.2.1 q
  rw [←eq];exact Rat.mul_le_mul_of_nonneg_left low (Rat.le_of_lt s.pos)

theorem same_or_skip (cur : Current R b H r W) (pos : 0 < q) (lim : q ≤ 1)
    (afford : q*(r/R) ≤ b/R) (act : S=Refill.saving q r W) :
    0 ≤ b-q*r ∧ b-q*r ≤ (R-S)/2 ∧ 0<R-S ∧
    (Current (R-S) (b-q*r) 0 (r-S) 0 ∨
      (S=r ∧ commitment 5 (R-S) (b-q*r) 0 (r-S) ≤ commitment 0 (R-S) (b-q*r) 0 0)) := by
  have c := cur.context
  obtain ⟨_,a,t,k,e,u⟩ := budget_after cur (Rat.le_of_lt pos) lim (c.take afford) act
  refine ⟨e,u,k,?_⟩
  by_cases finished : S=r
  · have ok : Current (R-S) (b-q*r) 0 (R-S) 0 :=
      ⟨k,Rat.le_refl,e,u,Rat.le_refl,Rat.le_refl⟩
    have m := first_dominates ok.context.slack ok.context.half ((0:Rat)/(R-S))
    right
    refine ⟨finished,?_⟩
    have zero : (0:Rat)/(R-S)=0 := by rw [Rat.div_def,Rat.zero_mul]
    rw [zero] at m
    unfold commitment
    rw [show r-S=0 by grind,zero]
    exact Rat.mul_le_mul_of_nonneg_left m (Rat.le_of_lt k)
  · have := cur.active
    exact .inl ⟨by grind,by grind,e,u,Rat.le_refl,Rat.le_refl⟩

end OnlineRTSP.Listing
