import Candidate.ChildStyle
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Licensed.child (h : Licensed m r C) (i : Index) (b : Bool) :
    Totalled m r (.child i b) (m.firstCheck r (.child i b)) := by
  let I := m.groups.clients
  let f := m.amounts r (.child i b)
  have e (x) (q : x∈I) := h.child_choice i b q
  have before : sumOn I (fun x => (f x).before)=m.status.R := by
    rw [←h.sum_ready,status,HeadRule.status,record_exact]
    simp only [h.balance,group_total m.groups h.book]
    rfl
  have time : sumOn I (fun x => (f x).bid)=m.halvesAt.length i b :=
    (sumOn_congr I (fun x p => (e x p).1)).trans (h.child_sum i b _)
  have money : sumOn I (fun x => (f x).loss)=m.halvesAt.loss i b := by
    rw [sumOn_congr I (fun x p => (e x p).2.1),sum_left,h.child_sum];rfl
  refine ⟨time,money,?_⟩
  change sumOn I (fun x => (f x).initial)=m.status.R-m.halvesAt.length i b+m.halvesAt.loss i b
  rw [←time,←money,←before,←sum_subtract,←sumOn_add]
  exact sumOn_congr _ (fun x q => (e x q).2.2)

end OnlineRTSP.Advance.Dock

