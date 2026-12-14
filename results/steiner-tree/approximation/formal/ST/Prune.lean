import ST.Model
import KSum.Truncation

namespace ST
open KSum KSum.BTree KSum.Physical KSum.Normalize
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {c : E → ℝ}

omit [DecidableEq V] in
theorem route_nonneg (hp : ∀ e, 0 ≤ c e) {x y : V} {l : ℝ} (h : Route G c x y l) :
    0 ≤ l := by
  obtain ⟨A,_,le⟩ := h
  exact (Finset.sum_nonneg (fun i _ => hp i)).trans le

omit [DecidableEq V] in
theorem tree_cost (hp : ∀ e, 0 ≤ c e) {t : BTree V}
    (h : t.Routed (Route G c)) : 0 ≤ t.cost := by
  induction t with
  | tip => exact le_rfl
  | fork v l a r b il ir =>
    obtain ⟨gl,ha,gr,hb⟩ := h
    exact add_nonneg (add_nonneg (add_nonneg (il gl) (route_nonneg hp ha)) (ir gr))
      (route_nonneg hp hb)

/-- Keep exactly one occurrence of each prescribed label. Unary vertices
are absorbed in the incoming stem. The height never increases. -/
theorem select_leaves (hp : ∀ e, 0 ≤ c e) (t : BTree V)
    (ht : t.Routed (Route G c)) (R : Finset V) (nr : R.Nonempty)
    (sub : R ⊆ t.labels.toFinset) :
    ∃ u : BTree V, ∃ d : ℝ, Route G c t.root u.root d ∧
      u.Routed (Route G c) ∧ d + u.cost ≤ t.cost ∧ u.height ≤ t.height ∧
      u.labels.Nodup ∧ u.labels.toFinset = R := by
  induction t generalizing R with
  | tip a =>
    have eq : R = {a} := by
      have le : R ⊆ {a} := by simpa [labels] using sub
      obtain ⟨x,hx⟩ := nr
      have := Finset.mem_singleton.mp (le hx)
      exact Finset.Subset.antisymm le (Finset.singleton_subset_iff.mpr (this ▸ hx))
    exact ⟨.tip a,0,route_zero G c a, trivial,by simp [cost],le_rfl,
      by simp [labels],by simp [labels,eq]⟩
  | fork v l a r b il ir =>
    obtain ⟨gl,ha,gr,hb⟩ := ht
    rw [labels,List.toFinset_append] at sub
    simp only [root,cost,height]
    have hl : 0 ≤ l.cost := tree_cost hp gl
    have hr : 0 ≤ r.cost := tree_cost hp gr
    have hn := route_nonneg hp ha
    have hm := route_nonneg hp hb
    let X := R ∩ l.labels.toFinset
    let Y := R \ l.labels.toFinset
    have sx : X ⊆ l.labels.toFinset := Finset.inter_subset_right
    have sy : Y ⊆ r.labels.toFinset := by
      intro x hx
      obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.mem_union.mp (sub h1)).resolve_left h2
    have un : X ∪ Y = R := by
      ext z
      simp [X,Y]; tauto
    rcases Finset.eq_empty_or_nonempty X with ex | nx
    · rw [ex,Finset.empty_union] at un
      obtain ⟨u,d,f,g,le,h,nd,eq⟩ := ir gr R nr (un ▸ sy)
      exact ⟨u,b+d, route_add G c hp hb f,g, by linarith,
        h.trans (Nat.le_succ_of_le (le_max_right ..)), nd,eq⟩
    rcases Finset.eq_empty_or_nonempty Y with ey | ny
    · rw [ey,Finset.union_empty] at un
      obtain ⟨u,d,f,g,le,h,nd,eq⟩ := il gl R nr (un ▸ sx)
      exact ⟨u,a+d,route_add G c hp ha f,g,by linarith,
        h.trans (Nat.le_succ_of_le (le_max_left ..)),nd,eq⟩
    obtain ⟨p,d,f,g,le,h,nd,eq⟩ := il gl X nx sx
    obtain ⟨q,e,i,j,le',h',nd',eq'⟩ := ir gr Y ny sy
    refine ⟨.fork v p (a+d) q (b+e),0,route_zero G c v,⟨g,route_add G c hp ha f,
      j,route_add G c hp hb i⟩,?_,?_,?_,?_⟩
    · simp only [cost]; linarith
    · exact Nat.succ_le_succ (max_le_max h h')
    · rw [labels,List.nodup_append]
      refine ⟨nd,nd',?_⟩
      intro x hx y hy e
      subst y
      have xx := eq ▸ List.mem_toFinset.mpr hx
      have yy := eq' ▸ List.mem_toFinset.mpr hy
      exact (Finset.mem_sdiff.mp yy).2 (sx xx)
    · rw [labels,List.toFinset_append,eq,eq',un]
end ST
