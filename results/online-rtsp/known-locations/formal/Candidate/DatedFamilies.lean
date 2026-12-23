import Candidate.DividePrice
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}


theorem timely_paths (h : Pairing d pool se s t o) (full : ∀ v, v ∈ pool)
    (hit : a ∈ labelList se t) (need : List V) (p : List (V × Rat)) (time : Rat) :
    ∃ F, rooted (contacts d pool se s t o a) need F ∧
      (∀ z ∈ o::(prefixAt p time).map Prod.fst, house d se t z=some a → z ∈ need → foundIn F z) ∧
      familyCost d F ≤ internalUse d se s t o (timelyEdges o p time) a+
        diameter d (cell d pool se t a) := by
  let v := (prefixAt p time).map Prod.fst
  have last (e : house d se t (endpoint o v)=some a) :
      d.d (center d se t o a) (endpoint o v) ≤ diameter d (cell d pool se t a) :=
    diameter_bound d (contact_iff.mp (h.center hit)).1 (cell_iff.mpr ⟨full _,e⟩)
  obtain ⟨F,y,c⟩ := make_paths h full hit (diameter_nonneg ..) last
  have v0 (x : V) :
      internalUse d se s t o (moves o v) a ≤ internalUse d se s t o (moves o (v++[x])) a := by
    rw [moves_join,internalUse,internalUse,List.flatMap_append,sum_append]
    exact Rat.le_trans (by rw [Rat.add_zero];exact Rat.le_refl)
      (Rat.add_le_add_left.mpr (nn_sum (fun _ _ => d.pos ..)))
  have m : internalUse d se s t o (moves o v) a ≤ internalUse d se s t o (timelyEdges o p time) a := by
    unfold timelyEdges;dsimp only;split <;> exact v0 _
  have ⟨q,b⟩ := y.focus need
  exact ⟨_,q,b,Rat.le_trans (focused_le ..) (Rat.le_trans c (Rat.add_le_add_right.mpr m))⟩

omit [DecidableEq V] in
theorem late_path (o : V) (p : List (V × Rat)) (time : Rat) :
    ∃ x l, lateEdges o p time=moves x l ∧ endpoint x l=o ∧
      (suffixAt p time).map Prod.fst ⊆ x::l := by
  unfold lateEdges
  cases suffixAt p time with
  | nil => exact ⟨o,[],rfl,rfl,by simp⟩
  | cons z t =>
    exact ⟨z.1,roadList o t,rfl,Route.via_endpoint ..,fun _ m => List.mem_append_left [o] m⟩

theorem later_paths (h : Pairing d pool se s t o) (full : ∀ v, v ∈ pool)
    (hit : a ∈ labelList se t) (need : List V) (p : List (V × Rat)) (time : Rat) :
    ∃ G, rooted (contacts d pool se s t o a) need G ∧
      (∀ z ∈ (suffixAt p time).map Prod.fst, house d se t z=some a → z ∈ need → foundIn G z) ∧
      familyCost d G ≤ internalUse d se s t o (lateEdges o p time) a := by
  obtain ⟨x,l,eq,endAt,sub⟩ := late_path o p time
  have last (e : house d se t (endpoint x l)=some a) : d.d (center d se t o a) (endpoint x l) ≤ 0 := by
    rw [endAt] at e ⊢;rw [center,ite_eq_left e,d.diag];exact Rat.le_refl
  obtain ⟨G,y,c⟩ := make_paths h full hit Rat.le_refl last
  rw [Rat.add_zero,←eq] at c
  obtain ⟨a,b⟩ := y.focus need
  exact ⟨_,a,fun _ m => b _ (sub m),Rat.le_trans (focused_le ..) c⟩

def laterThan (r : V → Rat) (time : Rat) (x : V) := decide (time<r x)

theorem divide_service (h : Pairing d pool se s t o) (full : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (pos : 0 ≤ time)
    (hit : a ∈ labelList se t) (sub : need ⊆ cell d pool se t a) :
    ∃ F G, Divided (contacts d pool se s t o a) need (laterThan r time) F G ∧
      familyCost d F ≤ internalUse d se s t o (timelyEdges o p time) a+
        diameter d (cell d pool se t a) ∧
      familyCost d G ≤ internalUse d se s t o (lateEdges o p time) a := by
  obtain ⟨F,f,u,e⟩ := timely_paths h full hit need p time
  obtain ⟨G,g,v,y⟩ := later_paths h full hit need p time
  refine ⟨F,G,⟨f,g,?_,?_⟩,e,y⟩
  · intro x m
    obtain ⟨a0,b0⟩ := cell_iff.mp (sub m)
    have seen := clock.complete.symm.subset a0
    rw [←time_cut p time,List.map_append,←List.cons_append] at seen
    exact (List.mem_append.mp seen).imp (fun i => u _ i b0 m) (fun i => v _ i b0 m)
  · intro x m late
    obtain ⟨a0,b0⟩ := cell_iff.mp (sub m)
    exact v _ (clock.unseen pos a0 (of_decide_eq_true late)) b0 m

end OnlineRTSP.Geo
