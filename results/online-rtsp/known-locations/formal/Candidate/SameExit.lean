import Candidate.GroupExecution
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

def Matches (now : Rat) (a b : Output V) :=
  Drive.throughTime now a.1.2.1=Drive.throughTime now b.1.2.1 ∧ (a.1.1≤now → a=b)

omit [DecidableEq V] in
theorem matches_self (now : Rat) (out : Output V) : Matches now out out :=
  ⟨rfl,fun _ => rfl⟩

omit [DecidableEq V] in
theorem Matches.preceded (w : Matches now out alt) (z : Refill.Payment V) :
    Matches now (prepend z out) (prepend z alt) :=
  ⟨Drive.through_attach _ w.1,fun e => congrArg (prepend z) (w.2 e)⟩

omit [DecidableEq V] in
theorem known_exit {z' : Refill.Payment V}
    (u : Refill.Agrees now z z') (delay : Rat) (p : 0≤delay)
    (m : Bool) (b : Rat) (K : Refill.Payment V → Rat) (l : Refill.Payment V → Journal) :
    Matches now (finish z delay m b (K z) (l z)) (finish z' delay m b (K z') (l z')) := by
  refine ⟨u.1,fun e => ?_⟩
  change z.1.1.1+delay≤now at e
  rw [u.2 (by grind)]

theorem known_cut (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time)) (seen : Drive.See π π' now) :
    Matches now (cutoffVisit d pool o π left time R b H r)
      (cutoffVisit d pool o π' left time R b H r) :=
  known_exit (Refill.account_known state d
    (basic_offer cur.valid Rat.le_refl (by decide +kernel)) seen time H false)
    (b-0*r-delayed b (R-r)) (by unfold delayed;grind) false _ (fun _ => 0) (fun _ => [])

theorem known_blanket (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time))
    (seen : Drive.See π π' now) (start : time≤now) :
    Matches now (blanketVisit d pool o π left time R b H r)
      (blanketVisit d pool o π' left time R b H r) := by
  unfold blanketVisit fixedOut
  rw [←Refill.quoted_same (seen.earlier start)]
  exact known_exit (Refill.account_known state d (uniform_action cur) seen time H false)
    _ (by grind) true _ (fun z => z.2.2)
    (fun z => bookExit b time (Refill.quote d pool o left π time) z.1.2)

theorem Chosen.known_sale (u : Chosen R b H r (Refill.quote d pool o left π time) c)
    (tag : 4<c.tag) (state : Refill.Standing pool vs left o)
    (seen : Drive.See π π' now) (start : time≤now) :
    Matches now (chargeVisit d pool o π left time R b H r c)
      (chargeVisit d pool o π' left time R b H r c) := by
  unfold chargeVisit sellOut
  rw [←Refill.quoted_same (seen.earlier start)]
  exact known_exit (Refill.account_known state d (u.sold tag).2 seen time H false)
    _ (by unfold delayed;grind) (locked c.j) _
    (fun z => balance z.2.2 (b-part c R b r*r) (R-r))
    (fun z => bookExit b time (Refill.quote d pool o left π time) z.1.2)

theorem same_hold (seen : Drive.See π π' time) (R b H r : Rat) (d : Network.Space V)
    (pool : List V) (o : V) (left : List V) (c : Code) :
    attemptHold d pool o π left time R b H r c=attemptHold d pool o π' left time R b H r c := by
  simp only [attemptHold,Refill.follow,ite_true,Refill.stay_same seen,Refill.quoted_same seen]

end OnlineRTSP.Listing

