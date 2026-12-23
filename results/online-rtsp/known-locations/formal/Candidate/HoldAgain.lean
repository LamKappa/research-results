import Candidate.StayExit
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

theorem Chosen.retain_now (u : Chosen R b H r W c) (tag : c.tag=4) (step : n<holdLimit)
    (bill : Refill.Recorded d pool vs o left π time r H (part c R b r) 0 0 0 true z)
    (due : W=Refill.quote d pool o left π time)
    (open0 : z.2.1≠r)
    (next : Served d pool vs o z.1.1.2.2 π z.1.1.1 false (n+1)
      (R-z.2.1) (b-part c R b r*r) 0 (r-z.2.1) out) :
    Served d pool vs o left π time false n R b H r (prepend z out) := by
  have t := bill.spent
  have old := next.used
  have available := Rat.mul_nonneg (u.funded (Nat.le_of_eq tag.symm)).1 (Rat.le_of_lt u.live.valid)
  have e : R-z.2.1-(r-z.2.1)=R-r := by grind
  refine ⟨bill.real.chain next.visit,next.timeLeft,?_,?_,next.nextH,?_,?_,
    next.credit.clear (by grind) H,?_,?_,?_⟩
  · dsimp only [prepend];grind
  · have v := next.space;rw [e] at v;exact v
  · have := next.waited;dsimp only [prepend];grind
  · exact next.readings.before bill.real (by grind) (by grind)
  · intro m
    obtain ⟨x,p,q,v⟩ := next.pending m
    have j := bill.real.2.subset (List.mem_append_right _ p)
    exact ⟨x,j,by grind,v⟩
  · intro v
    have a := u.hold_paid_now tag step bill due v
    dsimp only at a
    rw [ite_eq_right open0] at a
    have h := next.value v
    rw [e] at h
    change _ ≤ z.2.1+earned out+toGo out (R-r) v
    grind
  · have h := (bill.retained rfl).2.2.2.2.2
    rw [Rat.add_comm (z.1.1.1-(time+part c R b r*r))] at h
    have j := stay_cost (show 0≤z.1.1.1-(time+part c R b r*r) by grind) h
    have w := next.cost
    have m := float_drop step (Geo.diameter d vs)
    change out.1.1-(time+(b-out.2.2.1))+Network.via d o o out.1.2.2 ≤
      r-(z.2.1+earned out)+floatBudget n (Geo.diameter d vs)+
        3*Refill.gap (Network.via d o o left) r
    grind

end OnlineRTSP.Listing

