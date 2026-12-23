import Candidate.CarriedPrice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {H line march : List V} {start finish : Rat} {look : V → Rat}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}

variable {left : V → List V} {done need : List V} {q : Rat}

variable {r' : V → Rat} {f0 : Drive.Stops V}


theorem sweep_touched (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (sub : H ⊆ backbone d pool se t o) (r look : V → Rat) (m : x ∈ H)
    (e : project d se t o y=x)
    (enough : ∀ v, project d se t o v=x → r v ≤ look x) :
    y ∈ processed H (stopAt d pool se s t o q) r look := by
  have i := (back_iff.mp (sub m)).2
  have due := enough x i
  apply (processed_iff h all nn sub r look _).mpr
  rw [e]
  refine ⟨m,?_⟩
  cases j : house d se t x with
  | none =>
    have eq := (h.assembly.coarse.projects h.assembly.data h.assembly.root (all y)).2.1
    rw [e,j] at eq
    have k : y=x := by unfold project at e;rw [←eq] at e;exact e
    rw [first_off j,ite_eq_left due];exact List.mem_singleton.mpr k
  | some a =>
    have hit := h.assembly.coarse.ok.label j
    have eq := (paired_back h.assembly (sub m) hit).mp j
    have open0 : readyNow d pool se t a r (look x)=true := by
      apply ready_iff.mpr
      exact fun z w => enough _ ((project_eq (cell_iff.mp w).2 o).trans eq)
    have iy := (h.assembly.coarse.projects h.assembly.data h.assembly.root (all y)).2.1
    rw [e,j] at iy
    rw [first_on j,ite_eq_left due]
    dsimp only [playFirst];rw [ite_eq_left open0]
    by_cases k : y=x
    · exact List.mem_append_left _ (List.mem_singleton.mpr k)
    · exact List.mem_append_right _ ((left_full h all hit).mpr
        ⟨cell_iff.mpr ⟨all y,iy.symm⟩,by rw [eq];exact k⟩)

theorem must_return (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool) (nn : 0 ≤ q)
    (sub : H ⊆ backbone d pool se t o) (r look : V → Rat) (m : x ∈ H)
    (inc : x ∈ activePoints d pool se t o (processed H (stopAt d pool se s t o q) r look))
    (no : x≠o) : ∃ v, project d se t o v=x ∧ look x<r v := by
  obtain ⟨y,_,k,eq⟩ := ((survivor_iff.mp inc).2.2).resolve_left no
  apply Classical.byContradiction;intro none
  apply k;apply sweep_touched h all nn sub r look m eq
  intro v t
  have not0 : ¬ look x<r v := fun p => none ⟨v,t,p⟩
  grind

end OnlineRTSP.Geo
