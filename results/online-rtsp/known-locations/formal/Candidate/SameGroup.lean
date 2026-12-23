import Candidate.SameExit
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

theorem before_group (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time))
    (limit : n≤holdLimit) (room : budgetCount n R b≤fuel) (flat : Bool)
    (notYet : now<time) :
    Matches now (visitLoop g d pool o π fuel n flat left time R b H r)
      (visitLoop g d pool o π' fuel n flat left time R b H r) := by
  have other : Current R b H r (Refill.quote d pool o left π' time) :=
    ⟨cur.valid,cur.active,cur.remaining,cur.limited,cur.credit,(state.measured d π' time).1⟩
  have p := (execute_group f strict state cur limit room flat).visit.1
  have q := (execute_group f strict state other limit room flat).visit.1
  exact ⟨(p.future notYet).trans (q.future notYet).symm,fun m =>
    False.elim (by have := Rat.le_trans p.later m;grind)⟩

theorem know_group (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time))
    (limit : n≤holdLimit) (room : budgetCount n R b≤fuel) (flat : Bool)
    (seen : Drive.See π π' now) :
    Matches now (visitLoop g d pool o π fuel n flat left time R b H r)
      (visitLoop g d pool o π' fuel n flat left time R b H r) := by
  induction fuel generalizing n R b H r left time flat with
  | zero => exact matches_self ..
  | succ k ih =>
    by_cases begun : time≤now
    · have read := seen.earlier begun
      rw [visitLoop,visitLoop]
      cases flat
      · simp only [Bool.false_eq_true,ite_false,←Refill.quoted_same read]
        by_cases e : n=holdLimit
        · rw [ite_eq_left e,ite_eq_left e];exact known_cut state cur seen
        have step : n<holdLimit := by omega
        rw [ite_eq_right e,ite_eq_right e]
        have u := picked f cur
        split
        · rename_i tag
          have a := waiting_decreases (u.wait_legal tag).1 cur.context.pos n
          exact ih state (u.after_wait tag state) limit (by omega) _
        split
        · rename_i tag
          rw [←same_hold read]
          split
          · exact matches_self ..
          · rename_i more
            have h := u.action tag state
            have a := u.after_hold tag h more
            exact (ih h.next a (by omega) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
              (hold_decreases step R b _ _) room)) false).preceded _
        split
        · rename_i sale
          exact u.known_sale sale state seen begun
        · exact known_blanket state cur seen begun
      · rw [ite_eq_left rfl,ite_eq_left rfl]
        exact known_blanket state cur seen begun
    · exact before_group f strict state cur limit room flat (by grind)

theorem allot_known (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time)) (flat : Bool)
    (seen : Drive.See π π' now) :
    Matches now (allot g d pool o π flat left time R b H r)
      (allot g d pool o π' flat left time R b H r) :=
  know_group f strict state cur (Nat.zero_le _) (by unfold budgetCount;split <;> omega) flat seen

end OnlineRTSP.Listing

