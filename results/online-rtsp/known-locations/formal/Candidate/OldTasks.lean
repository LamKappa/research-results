import Candidate.InactiveBefore
import Candidate.DefaultWalk
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

variable {p : List V}

theorem Licensed.old_tasks (h : Licensed m r C) (law : Lawful m.requests m.order act)
    (site : act.stop=some k) (e : (m.hand act).1=pre++m.chair k::post) (v : x∈pre) :
    let a := m.decisionAt r act
    (m.before a tag x).2=(m.baseline x).2 ∧
    (tag x=m.atFront r x → m.before a tag x=m.reference r x) := by
  intro a
  have plan := h.opened law
  have hit : x∈(m.hand act).1 := by rw [e];exact List.mem_append_left _ v
  have early := plan.subset hit
  have off : x≠m.chair k := by
    have nx := plan.clean
    rw [e] at nx
    exact (List.nodup_append.mp nx).2.2 x v _ (.head _)
  obtain ⟨q,u,pay⟩ := h.before_price law site off early
  have cost : (m.before a tag x).2=(m.baseline x).2 := by
    change (m.amounts r act x).bid+
        extraPaid m.d (m.hand act).2.1 (m.amounts r act) (m.prepay r act) x=(m.baseline x).2
    rw [q,Rat.zero_add,extraPaid,baseline]
    by_cases y : x∈m.Q
    · have absent : x∉(m.hand act).2.1 := fun t =>
        of_decide_eq_true (List.mem_filter.mp ((h.advanced law).2.1 t)).2 y
      rw [ite_eq_right absent,ite_eq_left y,pay,q]
      change Refill.gap (via m.d x x []) 0=0
      rw [via_nil,m.d.diag];unfold Refill.gap;grind
    · rw [ite_eq_left ((h.advanced law).2.2 _ _ _ e x v y),ite_eq_right y];exact u
  refine ⟨cost,?_⟩
  intro same
  refine Prod.ext ?_ (cost.trans (reference_equal m r x).symm)
  change finishable m.done (m.hand act).2.1 m.rings tag (m.prepay r act) x=_
  rw [finishable,reference]
  by_cases y : x∈m.Q
  · have absent : x∉(m.hand act).2.1 := fun t =>
      of_decide_eq_true (List.mem_filter.mp ((h.advanced law).2.1 t)).2 y
    rw [ite_eq_right absent,ite_eq_left y,same,pay]
  · rw [ite_eq_left ((h.advanced law).2.2 _ _ _ e x v y),ite_eq_right y,baseline,ite_eq_right y]
    rfl

end OnlineRTSP.Advance.Dock

