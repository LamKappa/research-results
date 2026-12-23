import Candidate.HeadClock
import Candidate.VisibleColumn
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}

def atFront (m : Dock V) (r : V→Rat) (x : V) :=
  decide (m.rings x=[] ∧ r x≤m.reading x)
def reference (m : Dock V) (r : V→Rat) (x : V) : Task V :=
  if x∈m.Q then (transfer x m.done (m.atFront r x) ([],m.rings x),0)
  else m.baseline x
def defaultRide (m : Dock V) (r : V→Rat) :=
  column m.d (m.reference r) m.choice.1 m.o m.time m.P

theorem reference_equal (m : Dock V) (r : V→Rat) (x : V) :
    (m.reference r x).2=(m.baseline x).2 := by
  by_cases e : x∈m.Q <;> simp [reference,baseline,e]

theorem Starts.reference_clock (h : Starts m r C) (p : m.P=pre++x::post) :
    arrives m.d (m.reference r) m.o m.time pre x=m.reading x := by
  have z : m.former x=pre := first_part h.appointments.clear1 p
  rw [reading,z,arrives,arrives,workOf,workOf,
    sumOn_congr pre (fun v _ => reference_equal m r v)]

theorem Certified.reference_ready (h : Certified m r C) :
    AtEach m.d r (m.reference r) m.o m.time m.P := by
  intro l x w eq
  rw [h.toStarts.reference_clock eq,reference]
  have pos := h.clocking x
  have nn := m.d.pos m.o x
  split
  · refine ⟨?_,?_⟩
    · rw [transfer_dist,via_nil,m.d.diag];exact Rat.le_refl
    · intro i u
      simp only [transfer,List.append_nil] at u
      split at u
      · rename_i flag
        have p := of_decide_eq_true (Bool.and_eq_true_iff.mp flag).1
        obtain rfl := List.mem_singleton.mp u
        exact p.2
      · contradiction
  · obtain ⟨v,u⟩ := h.toStarts.guarded (x:=x) (by rw [eq];exact List.mem_append_right _ (.head _))
    exact ⟨v,fun i a => by have := u i a;grind⟩

theorem Certified.reference_match (h : Certified m r C) {D : Rat} (h' : Certified m r' D)
    (seen : Drive.See r r' now) :
    Drive.throughTime now (m.defaultRide r).2=Drive.throughTime now (m.defaultRide r').2 := by
  apply compare_column h.reference_ready h'.reference_ready
  intro l x u eq t
  rw [h.toStarts.reference_clock eq] at t
  have key : m.atFront r x=m.atFront r' x := by
    apply Bool.eq_iff_iff.mpr
    simp only [atFront,decide_eq_true_eq,seen x _ t]
  rw [reference,reference,key]

end OnlineRTSP.Advance.Dock

