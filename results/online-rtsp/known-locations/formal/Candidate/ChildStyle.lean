import Candidate.UniformAward
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem children_inside {I : Type} (a : Block I) (right : Bool) :
    (ids (side a right)).Sublist (ids a) := by
  cases a with
  | blank | single => exact List.nil_sublist _
  | join l r =>
    cases right
    · exact List.sublist_append_left .. 
    · exact List.sublist_append_right ..

omit [DecidableEq V] in
theorem part_sub {I : Type} {xs : List I} {f : I→List V} {i : I} (p : i∈xs) :
    (f i).Sublist (xs.flatMap f) := by
  obtain ⟨l,r,e⟩ := List.append_of_mem p
  rw [e,List.flatMap_append,List.flatMap_cons]
  exact (List.sublist_append_left ..).trans (List.sublist_append_right ..)

theorem Certified.child_sum (h : Certified m r C) (i : Index) (b : Bool) (f : V→Rat) :
    let z := ids (side (bag m.groups i) b)
    sumOn m.groups.clients (fun x => if x∈z then f x else 0)=sumOn z f := by
  intro z
  have p : z.Sublist (universe4.flatMap m.idsOf) :=
    (children_inside ..).trans (part_sub (f:=m.idsOf) (all4 i))
  have q := (stable_groups h).symm.nodup h.distinct
  have k := sum_perm (Join.use_bits h.distinct (p.nodup q)
    (fun _ a => (stable_groups h).subset (p.subset a))) f
  rw [Join.sum_mask,Join.bill] at k
  apply Eq.trans _ k
  apply sumOn_congr;intro y _
  simp only [Join.chooseOn,decide_eq_true_eq]

theorem Certified.child_choice (h : Certified m r C) (i : Index) (b : Bool)
    (k : x∈m.groups.clients) :
    let z := ids (side (bag m.groups i) b)
    let y := m.amounts r (.child i b) x
    y.bid=(if x∈z then m.groups.residual x else 0) ∧
    y.loss=3/2*(if x∈z then m.tariff.old x else 0) ∧ y.initial=y.before-y.bid+y.loss := by
  obtain ⟨j,p⟩ := h.on_bag k
  rw [amounts,h.inscribed p]
  simp only [lineCharge,trialRule,Lot.bid,Lot.rate,Lot.before,Lot.loss,Lot.initial,Lot.full,
    Lot.listed,premium,ideal,Bool.false_eq_true,ite_false,ite_true]
  split
  · rw [show Refill.rate 1=3/2 by decide +kernel];grind
  · rw [show Refill.rate 0=0 by decide +kernel];grind

end OnlineRTSP.Advance.Dock

