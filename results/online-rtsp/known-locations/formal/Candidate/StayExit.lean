import Candidate.ExitVisit
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

def spentAll (b r q : Rat) (z : Refill.Payment V) : Output V :=
  finish z 0 false (b-q*r) 0 []

theorem Chosen.sleep (u : Chosen R b H r W c) (tag : c.tag=1) (step : n<holdLimit)
    (next : Served d pool vs o left π (time+(b-pivot*R)) (locked c.j) n R (pivot*R)
       (nextCredit b H R) r out) :
    Served d pool vs o left π time false n R b H r out := by
  have j := (wait_time u.live (u.wait_legal tag).1).2.1
  have e : time≤time+(b-pivot*R) := by grind
  refine ⟨⟨next.visit.1.starts e,next.visit.2⟩,next.timeLeft,Rat.le_trans next.used j,
    next.space,next.nextH,?_,?_,next.credit.wait j,?_,
    fun v => Rat.le_trans (u.wait_pay tag step) (next.value v),?_⟩
  · have := next.waited;grind
  · intro x m
    obtain ⟨a,b,c,d⟩ := next.readings x m;exact ⟨by grind,by grind,c,d⟩
  · intro a
    obtain ⟨x,v,p,q⟩ := next.pending a;exact ⟨x,v,by grind,q⟩
  · have := next.cost;grind

theorem Chosen.end_hold (u : Chosen R b H r W c) (tag : c.tag=4) (step : n<holdLimit)
    (bill : Refill.Recorded d pool vs o left π time r H (part c R b r) 0 0 0 true z)
    (due : W=Refill.quote d pool o left π time)
    (full : z.2.1=r) (empty : z.1.1.2.2=[]) :
    Served d pool vs o left π time false n R b H r (spentAll b r (part c R b r) z) := by
  obtain ⟨k,h,f,aff⟩ := u.funded (Nat.le_of_eq tag.symm)
  have nn := Rat.mul_nonneg k (Rat.le_of_lt u.live.valid)
  have ⟨x,_,p,_,_,l⟩ := bill.retained rfl
  rw [←due] at x
  have t := bill.spent
  have g := budget_after u.live k h aff x
  rw [full] at g
  have done : (spentAll b r (part c R b r) z).1=z.1.1 := by
    change (z.1.1.1+0,z.1.1.2)=_
    rw [Rat.add_zero]
  refine ⟨by rw [done];exact bill.real,g.2.2.2.2.1,?_,g.2.2.2.2.2,Rat.le_refl,?_,
    by intro e i;change e∈([] : Journal) at i;contradiction,pass_empty ..,?_,?_,?_⟩
  · dsimp only [spentAll,finish];grind
  · rw [done];dsimp only [spentAll,finish];grind
  · rw [done,empty];intro a;contradiction
  · intro v
    have m := u.hold_paid_now tag step bill due v
    dsimp only at m;rw [ite_eq_left full] at m;exact m
  · rw [done]
    rw [Rat.add_comm (z.1.1.1-(time+part c R b r*r))] at l
    have m := stay_cost (show 0≤z.1.1.1-(time+part c R b r*r) by grind) l
    have lo := Geo.diameter_nonneg d vs
    have hi := float_low n lo
    dsimp only [spentAll,finish,earned]
    have nn : 0 ≤ Refill.gap (Network.via d o o z.1.1.2.2) (r-z.2.1) := by unfold Refill.gap;grind
    have ge : Network.via d o o z.1.1.2.2 - (r-z.2.1) ≤ Refill.gap (Network.via d o o z.1.1.2.2) (r-z.2.1) := by unfold Refill.gap;grind
    grind

end OnlineRTSP.Listing

