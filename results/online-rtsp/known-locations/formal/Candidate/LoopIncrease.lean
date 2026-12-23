import Candidate.HoldIncrease
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

theorem Scale.iteration (m : Scale d pool M) (f : ClosedBook g)
    (st : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time))
    (h : width R≤M) (w : width r≤M) (flat : Bool) (fuel n : Nat) :
    Increase (depthCap fuel) M time b H
      (visitLoop g d pool o π fuel n flat left time R b H r) := by
  induction fuel generalizing n M R b H r time left flat with
  | zero =>
    rw [visitLoop];constructor
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _
  | succ k ih =>
    rw [visitLoop]
    split
    · exact (m.blanket_height st cur h w π time).extra k
    split
    · exact (m.cut_height st cur h w π time).extra k
    have u := picked f cur
    dsimp only;split
    · rename_i tag
      have z := m.widen (show M≤16*M by omega)
      obtain ⟨s,y,a,c⟩ := after_credit m.large h b H time
      have result := ih (n:=n) (flat:=locked (order g R b H r (Refill.quote d pool o left π time)).j) z st (u.after_wait tag st) (by omega) (by omega)
      exact result.earlier (Nat.le_refl _) y a c
    split
    · rename_i tag
      obtain ⟨a,v,j,p⟩ := m.hold_delta st u tag h w π time
      split
      · exact full_spend m.large a p
      · rename_i more
        have bill := u.action tag st
        have live := u.after_hold tag bill more
        have z := m.widen (show M≤16*M by omega)
        have later := ih (n:=n+1) (flat:=false) z bill.next live v j
        have nn := rat_limits.1;have := m.large
        exact (later.earlier (M:=M) (time:=time) (H:=H) (Nat.le_refl _) p
          (by omega) (by omega)).prepend _
    split
    · rename_i tag;exact (m.charge_height st u tag h w π time).extra k
    · exact (m.blanket_height st cur h w π time).extra k

def groupUnits := depthCap (2*holdLimit+2)

theorem Scale.allotted (m : Scale d pool M) (f : ClosedBook g)
    (st : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time))
    (h : width R≤M) (w : width r≤M) (flat : Bool) :
    Increase groupUnits M time b H (allot g d pool o π flat left time R b H r) :=
  m.iteration f st cur h w flat (2*holdLimit+2) 0

end OnlineRTSP.Listing

