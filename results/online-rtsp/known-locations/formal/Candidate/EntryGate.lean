import Candidate.OneEntry
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable [DecidableEq V] {q : Rat}


def leads (vs u roots : List V) (g h : Graph V) (e : Edge V) :=
  entering u e && decide (e.1 ∈ reach vs (h++untouched u g) roots)

def gate (vs u roots : List V) (g h : Graph V) := g.find? (leads vs u roots g h)
def preferred (vs u roots late : List V) (g h : Graph V) :=
  match gate vs u late g h with
  | none => gate vs u roots g h
  | some e => some e

def restore (vs u roots late : List V) (g h : Graph V) :=
  (preferred vs u roots late g h).toList++(h++untouched u g)

theorem leads_iff : leads vs u roots g h e=true ↔
    entering u e=true ∧ e.1 ∈ reach vs (h++untouched u g) roots := by simp [leads]

omit [DecidableEq V] in
theorem local_union (a : Local vs g) (b : Local vs h) : Local vs (g++h) := by
  intro v m;exact (List.mem_append.mp m).elim (a v) (b v)

theorem local_kept (a : Local vs g) (u : List V) : Local vs (untouched u g) :=
  fun _ m => a _ (untouched_iff.mp m).1

theorem pair_info (v : preferred vs u roots late g h=some e) :
    e ∈ g ∧ entering u e=true := by
  rw [preferred] at v
  split at v
  · exact ⟨List.mem_of_find?_eq_some v,(leads_iff.mp (List.find?_some v)).1⟩
  · rename_i a found
    rw [← Option.some.inj v]
    exact ⟨List.mem_of_find?_eq_some found,(leads_iff.mp (List.find?_some found)).1⟩

theorem restore_local (a : Local vs g) (b : Local vs h) :
    Local vs (restore vs u roots late g h) := by
  apply local_union _ (local_union b (local_kept a u))
  cases f : preferred vs u roots late g h with
  | none => intro _ m;contradiction
  | some v =>
    intro e m;rw [List.mem_singleton.mp m];exact a _ (pair_info f).1

theorem base_in (vs u roots late : List V) (g h : Graph V) :
    h++untouched u g ⊆ restore vs u roots late g h :=
  fun _ m => List.mem_append_right _ m

theorem gate_misses (a : Local vs g) (b : Local vs h)
    (none0 : gate vs u roots g h=none) (p : Found g roots x) :
    Found (h++untouched u g) roots x := by
  have loc := local_union b (local_kept a u)
  let R := reach vs (h++untouched u g) roots
  have seeded : Starts roots (fun i => decide (i ∈ R)) :=
    fun _ m => decide_eq_true ((reach_iff loc).mpr (own _ m))
  have shut : Closed g (fun i => decide (i ∈ R)) := by
    intro e m ok
    have z : entering u e=false := by
      apply Bool.eq_false_iff.mpr
      intro y
      exact List.find?_eq_none.mp none0 e m (leads_iff.mpr ⟨y,of_decide_eq_true ok⟩)
    exact reach_closed loc roots _ (List.mem_append_right _ (untouched_iff.mpr ⟨m,z⟩)) ok
  exact (reach_iff loc).mp (of_decide_eq_true (p _ seeded shut))

end OnlineRTSP.Branch
