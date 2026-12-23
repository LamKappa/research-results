import Candidate.EntryGate
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable [DecidableEq V] {q : Rat}


theorem preserve_first {start : List V}
    (ok : SourcePart vs h roots u) (a : Local vs g) (b : Local vs h)
    (v : preferred vs u roots late g h=some e)
    (arrives : e.1 ∈ reach vs (h++untouched u g) start) (p : Found g start x) :
    Found (restore vs u roots late g h) start x := by
  let G := restore vs u roots late g h
  have full : h++untouched u g ⊆ G := base_in ..
  have loc : Local vs G := restore_local a b
  have early := (reach_iff (local_union b (local_kept a u))).mp arrives
  have added : e ∈ G := by unfold G restore;rw [v];exact .head _
  have visit : Found G start e.2 := (early.more (fun _ z => z) full).step added
  have inside (y) (m : y ∈ u) : Found G start y :=
    visit.via ((ok.strong _ (enters.mp (pair_info v).2).2 y m).more
      (fun _ z => z) (fun _ z => full (List.mem_append_left _ z)))
  let R := reach vs G start
  have shut : Closed g (fun i => decide (i ∈ R)) := by
    intro f m r
    cases z : entering u f with
    | false =>
      have keep := full (List.mem_append_right h (untouched_iff.mpr ⟨m,z⟩))
      exact reach_closed loc start f keep r
    | true => exact decide_eq_true ((reach_iff loc).mpr (inside _ (enters.mp z).2))
  exact (reach_iff loc).mp (of_decide_eq_true
    (p _ (fun _ m => decide_eq_true ((reach_iff loc).mpr (own _ m))) shut))

theorem preserve_roots (ok : SourcePart vs h roots u) (a : Local vs g) (b : Local vs h)
    (sub : late ⊆ roots) (p : Found g roots x) :
    Found (restore vs u roots late g h) roots x := by
  cases t : gate vs u late g h with
  | some e =>
    have chosen : preferred vs u roots late g h=some e := by rw [preferred,t]
    have arr := (leads_iff.mp (List.find?_some t)).2
    have local0 := local_union b (local_kept a u)
    have all := ((reach_iff local0).mp arr).more sub (fun _ z => z)
    exact preserve_first ok a b chosen ((reach_iff local0).mpr all) p
  | none =>
    cases f : gate vs u roots g h with
    | none => exact (gate_misses a b f p).more (fun _ h => h) (base_in ..)
    | some e =>
      have chosen : preferred vs u roots late g h=some e := by rw [preferred,t,f]
      exact preserve_first ok a b chosen (leads_iff.mp (List.find?_some f)).2 p

theorem preserve_late (ok : SourcePart vs h roots u) (a : Local vs g) (b : Local vs h)
    (p : Found g late x) :
    Found (restore vs u roots late g h) late x := by
  cases t : gate vs u late g h with
  | none => exact (gate_misses a b t p).more (fun _ h => h) (base_in ..)
  | some e =>
    have chosen : preferred vs u roots late g h=some e := by rw [preferred,t]
    exact preserve_first ok a b chosen (leads_iff.mp (List.find?_some t)).2 p

end OnlineRTSP.Branch
