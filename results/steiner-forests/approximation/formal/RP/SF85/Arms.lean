import RP.SF85.Projections
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

omit [Fintype V] [DecidableEq V] in
theorem path_contact (hf : g.forest F) (hx : g.walk F a x) (hi : i ∈ g.path F a x) :
    g.walk (g.path F a x) (g.ends i).1 a ∧ g.walk (g.path F a x) (g.ends i).2 a := by
  have h := (g.path_origin (g.path_walk hf hx)
    (g.path_min (g.path_walk (g.forest_sub hf (g.path_sub F a x)) (g.path_walk hf hx))
      ((g.path_sub _ _ _).trans (g.path_sub F a x)) hi)).2
  exact ⟨h,g.walk_trans (g.walk_symm (g.walk_edge hi)) h⟩

omit [Fintype V] [DecidableEq V] in
theorem arm_sub (hf : g.forest F) (hx : g.walk F a x) (hu : g.Foot F a B x u) :
    g.path F x u = g.path F a x \ g.hull F a B := by
  rw [g.path_symm _ x u,g.path_delete hf hu.1 hx (hu.2.subset.trans inter_subset_left),hu.2]
  ext i
  simp only [mem_sdiff,mem_inter]
  tauto

omit [Fintype V] [DecidableEq V] in
theorem arm_walk (hf : g.forest F) (hx : g.walk F a x) (hu : g.Foot F a B x u) :
    g.walk (F \ g.hull F a B) x u := by
  apply g.lift_walk (g.path_walk hf (g.walk_trans (g.walk_symm hx) hu.1))
  rw [g.arm_sub hf hx hu]
  exact sdiff_subset_sdiff (g.path_sub _ _ _) (Subset.refl _)

omit [Fintype V] [DecidableEq V] in
theorem on_hull (hf : g.forest F) (hu : g.Foot F a B x u) :
    g.walk (g.hull F a B) a u :=
  g.lift_walk (g.path_walk hf hu.1) (hu.2.subset.trans inter_subset_right)

omit [Fintype V] [DecidableEq V] in
theorem disjoint_walk {S' : Finset E} (hf : g.forest F) (hs : S' ⊆ F) (ht : T ⊆ F) (hh : Disjoint S' T)
    (h1 : g.walk S' x y) (h2 : g.walk T x y) : x=y := by
  have he : g.path F x y = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ h => disjoint_left.mp hh
      (g.path_min h1 hs h) (g.path_min h2 ht h))
  exact g.empty_eq (he ▸ g.path_walk hf (g.lift_walk h1 hs) : g.walk ∅ x y)

omit [Fintype V] [DecidableEq V] in
theorem separate_arms (hf : g.forest F) (hx : g.walk F a x) (hy : g.walk F a y)
    (hu : g.Foot F a B x u) (hv : g.Foot F a B y v) (hne : u ≠ v) :
    Disjoint (g.path F x u) (g.path F y v) := by
  apply disjoint_left.mpr
  intro i hi hj
  have ha : g.walk (g.hull F a B) u v :=
    g.walk_trans (g.walk_symm (g.on_hull hf hu)) (g.on_hull hf hv)
  have hem (z b : V) (hz : g.walk F a z) (h : g.Foot F a B z b) (he : i ∈ g.path F z b) :
      g.walk (F \ g.hull F a B) (g.ends i).1 b := by
    rw [g.path_symm] at he
    apply g.lift_walk (g.path_contact hf (g.walk_trans (g.walk_symm h.1) hz) he).1
    rw [g.path_symm,g.arm_sub hf hz h]
    exact sdiff_subset_sdiff (g.path_sub _ _ _) (Subset.refl _)
  exact hne (g.disjoint_walk hf (g.hull_sub _ _ _) sdiff_subset disjoint_sdiff_self_right ha
    (g.walk_trans (g.walk_symm (hem x u hx hu hi)) (hem y v hy hv hj)))

omit [Fintype V] [DecidableEq V] in
theorem through_arm (hf : g.forest F) (hx : g.walk F a x) (hy : g.walk F a y)
    (hu : g.Foot F a B x u) (hv : g.Foot F a B y v) (hne : u ≠ v) :
    g.path F x u ⊆ g.path F x y := by
  intro i hi
  have him : i ∉ g.hull F a B := (mem_sdiff.mp ((g.arm_sub hf hx hu) ▸ hi :
    i ∈ g.path F a x \ g.hull F a B)).2
  rcases mem_union.mp (g.path_triangle F x y u hi) with h|h
  · exact h
  have h' := (mem_union.mp (g.path_triangle F y v u h)).resolve_left
    (disjoint_left.mp (g.separate_arms hf hx hy hu hv hne) hi)
  exact False.elim (him (g.path_min (g.walk_trans (g.walk_symm (g.on_hull hf hv))
    (g.on_hull hf hu)) (g.hull_sub _ _ _) h'))

end
end R85.Net

