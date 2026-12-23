import Candidate.OldTasks
import Candidate.OrderIndices
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem Licensed.no_action_yet (h : Licensed m r C) (law : Lawful m.requests m.order act)
    (site : act.stop=some k) (e : (m.hand act).1=pre++m.chair k::post) :
    let a := m.decisionAt r act
    ∀ x∈pre,m.before a (m.flags a r) x=m.reference r x := by
  intro a x hit
  obtain ⟨l,u,p⟩ := List.append_of_mem hit
  have edge : pre<+:a.pre := ⟨_,e.symm⟩
  have a0 : a.pre<+:m.P := (h.advanced law).1
  have q : m.former x=l := front_sub h.toStarts.appointments.clear1 (edge.trans a0) p
  have p1 : a.pre.takeWhile (fun y => decide (y≠x))=l :=
    front_sub (h.opened law).clean edge p
  have same : m.visitedAt a x=m.reading x := by
    rw [visitedAt,reading,p1,q]
    have s : workOf (m.before a (fun _ => false)) l=workOf m.baseline l := by
      apply sumOn_congr
      intro v mem
      have m0 : v∈pre := by rw [p];exact List.mem_append_left _ mem
      exact (h.old_tasks (tag:=fun _ => false) law site e m0).1
    rw [arrives,arrives,s]
  apply (h.old_tasks law site e hit).2
  have t : x∈a.pre := edge.subset hit
  simp [flags,atFront,same,t]

theorem Licensed.event_clock (h : Licensed m r C) (law : Lawful m.requests m.order act)
    (site : act.stop=some k) (e : (m.hand act).1=pre++m.chair k::post) :
    let a := m.decisionAt r act
    arrives m.d (m.before a (m.flags a r)) m.o m.time pre (m.chair k)=m.due act.stop := by
  intro a
  have top : m.former (m.chair k)=pre :=
    front_sub h.toStarts.appointments.clear1 (h.advanced law).1 e
  have step : workOf (m.before a (m.flags a r)) pre=workOf m.baseline pre := by
    apply sumOn_congr;intro y v
    exact (h.old_tasks (tag:=m.flags a r) law site e v).1
  rw [site,due,reading,top,arrives,arrives,step]

end OnlineRTSP.Advance.Dock

