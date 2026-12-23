import Candidate.ReverseRuns
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}


theorem make_paths (h : Pairing d pool se s t o) (full : ∀ v, v ∈ pool)
    (hit : a ∈ labelList se t) (nn : 0 ≤ E)
    (last : house d se t (endpoint x l)=some a →
       d.d (center d se t o a) (endpoint x l) ≤ E) :
    ∃ F, Collected d se t a (contacts d pool se s t o a) x l F ∧
      familyCost d F ≤ internalUse d se s t o (moves x l) a+E := by
  let c := center d se t o a
  induction l generalizing x with
  | nil =>
    have zero : internalUse d se s t o (moves x []) a=0 := rfl
    rw [zero,Rat.zero_add]
    by_cases present : house d se t x=some a
    · refine ⟨[(c,[x])],⟨?_,?_,fun _ => ⟨_,_,_,rfl,rfl⟩⟩,?_⟩
      · intro y m;rw [List.mem_singleton.mp m];exact h.center hit
      · intro y m _;exact ⟨_,.head _,m⟩
      · rw [family_cons,next_length,empty_length,Rat.add_zero]
        change d.d c x+0 ≤ _
        rw [Rat.add_zero];exact last present
    · refine ⟨[],⟨by simp,?_,fun k => False.elim (present k)⟩,nn⟩
      intro y m e;rw [List.mem_singleton.mp m] at e;contradiction
  | cons y l ih =>
    obtain ⟨F,u,p⟩ := ih (x:=y) last
    rw [extend_inside]
    by_cases left : house d se t x=some a
    · by_cases right : house d se t y=some a
      · obtain ⟨G,cost,bill⟩ := u.prepend right x
        refine ⟨G,cost,?_⟩
        have eq : sumOn (innerEdge d se s t o a (x,y)) (fare d)=d.d x y := by
          simp [innerEdge,left,right,sumOn,fare,Rat.add_zero]
        rw [eq];grind
      · have room := h.image (cell_iff.mpr ⟨full x,left⟩)
        refine ⟨_,u.attach room x,?_⟩
        have eq : sumOn (innerEdge d se s t o a (x,y)) (fare d)=d.d x (project d se s o x) := by
          simp [innerEdge,left,right,sumOn,fare,Rat.add_zero]
        rw [eq,family_cons,next_length,empty_length,d.symm (project d se s o x) x];grind
    · have z : 0 ≤ sumOn (innerEdge d se s t o a (x,y)) (fare d) := nn_sum (fun _ _ => d.pos ..)
      exact ⟨F,u.pass left,by grind⟩

omit [DecidableEq V] in
theorem length_shorter (d : Space V) (x : V) (h : l.Sublist line) :
    length d x l ≤ length d x line := by
  have e := via_subsequence d x (endpoint x line) h
  rw [via_exact,via_exact,d.diag] at e
  have := d.pos (endpoint x l) (endpoint x line);grind

def focused (need : List V) (F : Branch.Family V) :=
  F.map fun q => (q.1,q.2.filter (fun x => decide (x ∈ need)))

theorem focused_le (d : Space V) (need : List V) (F : Branch.Family V) :
    familyCost d (focused need F) ≤ familyCost d F := by
  rw [familyCost,familyCost,Branch.assignment_cost,Branch.assignment_cost,focused,sum_map]
  exact sumOn_mono _ (fun _ _ => length_shorter d _ List.filter_sublist)

theorem Collected.focus (h : Collected d se t a fixed x l F) (need : List V) :
    (∀ v ∈ focused need F, v.1 ∈ fixed ∧ v.2 ⊆ need) ∧
    (∀ z ∈ x::l, house d se t z=some a → z ∈ need → ∃ u ∈ focused need F, z ∈ u.2) := by
  refine ⟨?_,?_⟩
  · intro v m;obtain ⟨u,q,rfl⟩ := List.mem_map.mp m
    exact ⟨h.roots u q,fun _ k => of_decide_eq_true (List.mem_filter.mp k).2⟩
  · intro z m k p;obtain ⟨v,q,r⟩ := h.jobs _ m k
    exact ⟨_,List.mem_map.mpr ⟨v,q,rfl⟩,List.mem_filter.mpr ⟨r,decide_eq_true p⟩⟩

end OnlineRTSP.Geo
