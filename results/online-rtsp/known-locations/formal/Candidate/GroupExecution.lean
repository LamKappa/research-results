import Candidate.VisitLoop
namespace OnlineRTSP.Listing
open Enclose 
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

theorem Chosen.action (u : Chosen R b H r (Refill.quote d pool o left π time) c)
    (tag : c.tag=4) (state : Refill.Standing pool vs left o) :
    Refill.Recorded d pool vs o left π time r H (part c R b r) 0 0 0 true
      (attemptHold d pool o π left time R b H r c) :=
  let e := u.funded (Nat.le_of_eq tag.symm)
  Refill.payment state d (basic_offer u.live.valid e.1 e.2.1) π time H true

theorem Chosen.after_hold (u : Chosen R b H r (Refill.quote d pool o left π time) c)
    (tag : c.tag=4)
    (bill : Refill.Recorded d pool vs o left π time r H (part c R b r) 0 0 0 true z)
    (p : z.2.1≠r) :
    Current (R-z.2.1) (b-part c R b r*r) 0 (r-z.2.1)
      (Refill.quote d pool o z.1.1.2.2 π z.1.1.1) := by
  obtain ⟨k,h,_,f⟩ := u.funded (Nat.le_of_eq tag.symm)
  have l := budget_after u.live k h f (bill.retained rfl).1
  have e := u.live.active
  exact ⟨by grind,by grind,l.2.2.2.2.1,l.2.2.2.2.2,Rat.le_refl,(bill.next.measured d π z.1.1.1).1⟩

theorem Chosen.after_wait (u : Chosen R b H r (Refill.quote d pool o left π time) c)
    (tag : c.tag=1) (state : Refill.Standing pool vs left o) :
    Current R (pivot*R) (nextCredit b H R) r
      (Refill.quote d pool o left π (time+(b-pivot*R))) := by
  obtain ⟨k,_,x,h,_⟩ := wait_time u.live (u.wait_legal tag).1
  exact ⟨u.live.valid,u.live.active,k,x,h,(state.measured d π _).1⟩

theorem execute_group (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time))
    (limit : n≤holdLimit) (room : budgetCount n R b≤fuel) (flat : Bool) :
    Served d pool vs o left π time flat n R b H r
      (visitLoop g d pool o π fuel n flat left time R b H r) := by
  induction fuel generalizing n R b H r left time flat with
  | zero => unfold budgetCount at room;split at room <;> omega
  | succ k ih =>
    rw [visitLoop]
    cases flat
    · rw [ite_eq_right (by decide)]
      split
      · rename_i e;rw [e];exact has_cut state cur
      rename_i e
      have step : n<holdLimit := by omega
      have u := picked f cur
      dsimp only;split
      · rename_i tag
        have mark := waiting_decreases (u.wait_legal tag).1 cur.context.pos n
        exact u.sleep tag step (ih state (u.after_wait tag state) limit (by omega) _)
      rename_i skip
      split
      · rename_i tag
        have z := u.action tag state
        split
        · rename_i end0
          have v := u.funded (Nat.le_of_eq tag.symm)
          exact u.end_hold tag step z rfl end0
            (Refill.depleted state d strict (basic_offer cur.valid v.1 v.2.1) π time H end0)
        · rename_i more
          have a := u.after_hold tag z more
          have rec0 := ih z.next a (by omega) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
             (hold_decreases step R b _ _) room)) false
          exact u.retain_now tag step z rfl more rec0
      rename_i nohold
      split
      · rename_i sale
        exact u.sells sale step (Refill.payment state d (u.sold sale).2 π time H false) rfl
      · rename_i stop
        have := u.usable
        exact (has_blanket state cur n).lower (u.into_flat (by omega) step)
    · rw [ite_eq_left rfl]
      exact has_blanket state cur n

theorem allocated (f : ClosedBook g) (strict : ∀ x y, d.d x y=0 → x=y)
    (state : Refill.Standing pool vs left o)
    (cur : Current R b H r (Refill.quote d pool o left π time)) (flat : Bool) :
    Served d pool vs o left π time flat 0 R b H r
      (allot g d pool o π flat left time R b H r) :=
  execute_group f strict state cur (Nat.zero_le _) (by unfold budgetCount;split <;> omega) flat

end OnlineRTSP.Listing

