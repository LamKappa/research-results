import Candidate.ReadCap
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

def solvent (l : Journal) := ∀ e∈l, 0≤e.1

theorem in_balance (b0 : 0≤b) (debit : S≤b)
    (lim : ∀ x∈l,x.1≤S) (time W : Rat) :
    solvent (bookExit b time W l) := by
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact b0
  · obtain ⟨j,t,rfl⟩ := List.mem_map.mp m
    have := lim j t;dsimp only;grind

theorem enough_blanket (st : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time)) :
    solvent (audit (blanketVisit d pool o π left time R b H r)) := by
  have := (uniform_time cur).1
  exact in_balance cur.remaining (by grind : b/R*r≤b)
    (Geo.charge_limit st d (uniform_action cur) π time H) _ _

theorem Chosen.enough_sale (u : Chosen R b H r (Refill.quote d pool o left π time) c)
    (st : Refill.Standing pool vs left o) (tag : 4<c.tag) :
    solvent (audit (chargeVisit d pool o π left time R b H r c)) :=
  in_balance u.live.remaining (u.funded (Nat.le_of_lt tag)).2.2.2
    (Geo.charge_limit st d (u.sold tag).2 π time H) _ _

theorem affordable (f : ClosedBook g) (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time))
    (flat : Bool) (fuel n : Nat) :
    solvent (audit (visitLoop g d pool o π fuel n flat left time R b H r)) := by
  induction fuel generalizing n R b H r left time flat with
  | zero => intro _ h;contradiction
  | succ k ih =>
    rw [visitLoop];split
    · exact enough_blanket state cur
    split
    · intro _ h;contradiction
    have u := picked f cur
    dsimp only;split
    · rename_i tag;exact ih state (u.after_wait tag state) _ _
    split
    · rename_i tag
      split
      · intro _ h;contradiction
      · rename_i more
        have a := u.action tag state
        exact ih a.next (u.after_hold tag a more) false (n+1)
    split
    · rename_i tag;exact u.enough_sale state tag
    · exact enough_blanket state cur

end OnlineRTSP.Listing

