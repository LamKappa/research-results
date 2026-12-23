import Candidate.FirstSegments
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
open Batch
variable {act : Action} {k : Index} {b : Rule}

theorem seen_equal (m : Dock V) (a : Decision V) (tag : V→Bool) (nd : a.pre.Nodup)
    (e : a.pre=pre++x::post) :
    m.visitedAt a x=arrives m.d (m.before a tag) m.o m.time pre x := by
  rw [visitedAt,first_part nd e];rfl

theorem Licensed.stamp (h : Licensed m r C) (q : Lawful m.requests m.order act)
    (e : (m.hand act).1=pre++x::post) (tag : V→Bool) :
    m.reading x≤arrives m.d (m.before (m.decisionAt r act) tag) m.o m.time pre x := by
  have v := h.opened q
  obtain ⟨p,_,z⟩ := h.advanced q
  have old : m.former x=pre := front_sub h.toStarts.appointments.clear1 p e
  rw [reading,old,arrives,arrives]
  apply Rat.add_le_add_left.mpr
  apply sumOn_mono
  intro y m0
  have member : y∈m.X :=
    v.subset (by rw [e];exact List.mem_append_left _ m0)
  have w := h.work q
  by_cases late : y∈m.Q
  · rw [baseline,ite_eq_left late]
    exact w.nonnegative member
  · have k := z pre x post e y m0 late
    rw [baseline,ite_eq_right late]
    change (m.groups.residual y)≤(m.amounts r act y).bid+extraPaid m.d (m.hand act).2.1
      (m.amounts r act) (m.prepay r act) y
    rw [extraPaid,ite_eq_left k]
    exact (Terms.limits (w.valid y member)).2.2.2.2.1

theorem Licensed.ready (h : Licensed m r C) (q : Lawful m.requests m.order act) :
    let a := m.decisionAt r act
    AtEach m.d r (m.before a (m.flags a r)) m.o m.time a.pre := by
  intro a pre x post e
  have v := h.opened q
  have k := h.work q
  have inc : x∈m.X := v.subset (by change x∈a.pre;rw [e];exact List.mem_append_right pre (.head post))
  have eq := seen_equal m a (m.flags a r) v.clean e
  let T := arrives m.d (m.before a (m.flags a r)) m.o m.time pre x
  have lo : m.reading x≤T := h.stamp q e _
  have wait : m.time≤T := by have := h.clocking x;have := m.d.pos m.o x;grind
  apply k.paid_at inc
  · intro gone y j
    have w := List.mem_filter.mp ((h.advanced q).2.1 gone)
    exact Rat.le_trans (h.toStarts.only_pre w.1 (of_decide_eq_true w.2) y j) wait
  · intro _
    refine ⟨_,?_,(h.pays_local inc q).2.1⟩
    rw [sampleTime];split
    · exact Rat.le_trans (sample_before m.d m.pool x (m.rings x) r
        (by have := h.clocking x;have := m.d.pos m.o x;grind)) lo
    · exact wait
  · intro flag _
    exact eq ▸ ((charged_flag m a r x).mp flag).2.2

end OnlineRTSP.Advance.Dock

