import Candidate.LowerAction
import Candidate.UpperAction
namespace OnlineRTSP.Deterministic
variable {V : Type} {r : Request} {o : List Nat} {x : Nat} {i j : Index}
  {k n d : Nat} {t : Ticket} {a : Action} {v : Rat} {w : Bool}

theorem from_deck (small : Slim r) (heads : r.heads≤3) (path : Reachable r.menu.ask o)
    (entry : r∈allRequests) (loc : access r o=some k) (mem : a∈deck r k) : Lawful r o a := by
  obtain ⟨v,u,h,_⟩ := access_valid entry path
  obtain rfl := Option.some.inj (u.symm.trans loc)
  rcases List.mem_cons.mp mem with e|e
  · subst a;trivial
  · obtain ⟨z,zx,w⟩ := List.mem_flatMap.mp e
    have ok := (h z zx).2.2
    unfold translate at w
    split at w
    · rename_i p;exact lower_law small heads p ok w
    · rename_i p;exact upper_law small path (by omega) ok w

def actionHead : Action→Bool
  | .front .. | .keep .. | .mix .. => true
  | _ => false

theorem Lawful.rates (h : Lawful r o a) (z : Record16) (q : Cash) (b : Halves) (u : Rat) :
    let t := a.quote z q b u
    Covers t.table (actionHead a) ∧ t.table∈priceTables := by
  have basic : ordinary ∈ priceTables := by simp [priceTables]
  cases a with
  | direct | child | measured | bulk => exact ⟨end_ordinary,basic⟩
  | keep w _ _ => exact ⟨end_main w,main_legal w⟩
  | mix w v n i k f =>
    have a : Covers (mixTable w v) true := by
      rw [mixTable];split
      · exact end_slim
      · exact end_main w
    exact ⟨a,mix_prices w v⟩
  | front t i j f b => exact h.2.2.2.2

end OnlineRTSP.Deterministic

