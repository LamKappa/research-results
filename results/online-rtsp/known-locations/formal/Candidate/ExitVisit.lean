import Candidate.VisitResult
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

def sellOut (c : Code) (R b r W time : Rat) (z : Refill.Payment V) : Output V :=
  let q := part c R b r
  let B := b-q*r
  let T := delayed B (R-r)
  finish z (B-T) (locked c.j) T (balance z.2.2 B (R-r)) (bookExit b time W z.1.2)

def fixedOut (R b r W time : Rat) (z : Refill.Payment V) : Output V :=
  let B := b-b/R*r
  finish z (B-B) true B z.2.2 (bookExit b time W z.1.2)

def cutOut (R b r : Rat) (z : Refill.Payment V) : Output V :=
  let B := delayed b (R-r)
  finish z (b-0*r-B) false B 0 []

theorem Chosen.sells (u : Chosen R b H r W c) (tag : 4<c.tag) (step : n<holdLimit)
    (bill : Refill.Recorded d pool vs o left π time r H (part c R b r)
      c.a (c.M (b/R) (r/R)) c.omega false z)
    (due : W=Refill.quote d pool o left π time) :
    Served d pool vs o left π time false n R b H r (sellOut c R b r W time z) := by
  have s := u.live
  have ⟨nn,_,_,f⟩ := u.funded (Nat.le_of_lt tag)
  have pos := Rat.mul_nonneg nn (Rat.le_of_lt s.valid)
  have ⟨l,a,k,p⟩ := clip_box (show 0≤R-r by have := s.active;grind)
    (show 0≤b-part c R b r*r by grind) z.2.2
  have w := real_debit bill due b _ a
  exact on_exit bill pos ⟨l,a,k,p⟩ w.2.1 w.1 (exit_pending bill b W)
    (u.leave_paid_now tag step bill due)

theorem fixed_served (s : Current R b H r W) (n : Nat)
    (bill : Refill.Recorded d pool vs o left π time r H (b/R) 0 0 0 false z)
    (due : W=Refill.quote d pool o left π time) :
    Served d pool vs o left π time true n R b H r (fixedOut R b r W time z) := by
  have ⟨l,u⟩ := uniform_time s
  have w := real_debit bill due b _ Rat.le_refl
  exact on_exit bill (Rat.mul_nonneg s.context.slack (Rat.le_of_lt s.valid))
    ⟨l,Rat.le_refl,u,bill.credit⟩ w.2.2 w.1 (exit_pending bill b W)
    (real_uniform bill due s n)

theorem Served.lower (a : Served d pool vs o left π time m n R b H r out)
    (e : openBill flat n R b H r≤openBill m n R b H r) :
    Served d pool vs o left π time flat n R b H r out :=
  ⟨a.visit,a.timeLeft,a.used,a.space,a.nextH,a.waited,a.readings,a.credit,a.pending,
    fun v => Rat.le_trans e (a.value v),a.cost⟩

theorem cut_served (s : Current R b H r W)
    (bill : Refill.Recorded d pool vs o left π time r H 0 0 0 0 false z)
    (free : z.2.1=0) :
    Served d pool vs o left π time false holdLimit R b H r (cutOut R b r z) := by
  have ⟨l,u,h,_⟩ := clip_box (show 0≤R-r by have := s.active;grind) s.remaining H
  refine on_exit bill (by grind) ⟨l,by grind,h,Rat.le_refl⟩ (pass_empty ..)
    (by intro e i;contradiction) ?_ ?_
  · intro p
    obtain ⟨x,k,v,_⟩ := bill.future rfl p
    exact ⟨x,k,v,by intro e i;contradiction⟩
  · intro v
    rw [free,Rat.zero_add]
    exact to_cut s v

theorem fee_free (d : Network.Space V) (pool : List V) (o : V) (left : List V)
    (π : V → Rat) (time H r : Rat) :
    (Refill.follow d pool o left false 0 0 r H π time).2.1=0 := by
  simp only [Refill.follow,Bool.false_eq_true,ite_false,Refill.reportCost,ite_true,
    show Refill.rate 0=0 by decide +kernel,Rat.zero_mul,Rat.sub_self]

end OnlineRTSP.Listing

