import Candidate.Offline2087.TurnProof
namespace Offline2087.Roll
open OnlineRTSP OnlineRTSP.Network Quota Color Channel Circle Island
variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {r : Roll C V} {t : Cell} {i : C} {x : V} {e : Edge V}
    {g : Paint C V} {claim : V → C} {l : C → List V}

def atEnd (r : Roll C V) := r.entry::(r.road++[r.entry])
def still (r : Roll C V) := Paint.loopAt r.b.axis.late r.home r.atEnd
def simple (r : Roll C V) := Paint.append r.prior r.still
def add (r : Roll C V) := r.slack+r.extra+2*r.b.D
def chosen (r : Roll C V) :=
  if r.s<1 ∧ 1-r.s≤r.h then r.output else r.simple

theorem Base.path (a : r.Base) :
    via r.b.d r.home r.home r.atEnd ≤ r.h+r.extra+2*r.b.D := by
  let d := r.b.d
  have e : via d r.home r.home r.atEnd =
      d.d r.home r.entry + (via d r.entry r.entry r.road + d.d r.entry r.home) := by
    rw [atEnd,via_step,via_exact,endpoint_join];rfl
  have x := a.charged
  have l := a.good.dia r.home r.entry
  have k := a.good.dia r.entry r.home
  unfold d at e
  rw [e];grind

theorem Base.still (a : r.Base) :
    Paint.Loops r.b.axis r.b.marks r.still ∧
    (∀ v, r.central v=true → r.b.Served r.still v) ∧
    (∀ i, r.b.axis.rank i≤r.b.axis.rank r.b.axis.late →
      Paint.bill r.b.axis r.b.d r.still i≤r.h+r.extra+2*r.b.D) ∧
    ∀ i, r.b.axis.rank r.b.axis.late<r.b.axis.rank i →
      Paint.bill r.b.axis r.b.d r.still i=0 := by
  refine ⟨Paint.loopAt_ok a.latest a.here _,?_,?_,?_⟩
  · intro v m
    refine ⟨_,a.latest,a.good.axis.latest (a.good.priority v),List.mem_append_right _ ?_⟩
    rw [Roll.still,Paint.loopAt,ite_eq_left rfl]
    exact Paint.inside _ _ (.tail _ (List.mem_append_left [r.entry] (a.route v m)))
  · intro i e;rw [Roll.still,Paint.time_fee _ a.good.axis,ite_eq_left e];exact a.path
  · intro i e;rw [Roll.still,Paint.time_fee _ a.good.axis,ite_eq_right (by omega)]

theorem Base.simple (a : r.Base) :
    r.b.Complete r.simple (max 1 r.s + r.h + r.add) := by
  obtain ⟨u,v,p,q⟩ := a.still
  refine ⟨a.priorOK.extend u,?_,?_⟩
  · intro x
    by_cases k : r.central x=true
    · exact (v x k).right _
    · have t : r.b.Served r.prior x := a.early x (by grind)
      exact t.left _
  · intro i
    have c := (a.good.axis.unit i).2
    have t := a.paid i
    rw [Roll.simple,Paint.append_bill,add]
    by_cases e : r.b.axis.rank i≤r.b.axis.rank r.b.axis.late
    · have := p i e;grind
    · rw [q i (by omega)]
      have z := a.good.diameter
      have n : 0≤via r.b.d r.entry r.entry r.road :=
        nn_sum (l:=moves r.entry (r.road++[r.entry])) (f:=fare r.b.d) (fun _ _ => r.b.d.pos ..)
      have := a.charged;grind
end Offline2087.Roll
