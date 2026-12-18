import RP.SF85.Closest
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}


omit [Fintype V] [DecidableEq V] in
theorem mid_walk (hf : g.forest F) (hw : g.walk F a x)
    (hs : g.path F a x ⊆ g.path F a y) (ht : g.path F a y ⊆ g.path F a z')
    (hy : g.walk F a y) (hz : g.walk F a z') :
    g.between F x y z' := by
  apply g.subset_between hf (g.walk_trans (g.walk_symm hw) hy)
  rw [g.path_delete hf hw hy hs,g.path_delete hf hw hz (hs.trans ht)]
  exact sdiff_subset_sdiff ht (Subset.refl _)

omit [Fintype V] [DecidableEq V] in
theorem both_halves (hf : g.forest F) (hw : g.walk F x y) (hb : g.between F x u y) :
    g.path F x u ⊆ g.path F x y ∧ g.path F u y ⊆ g.path F x y ∧
    Disjoint (g.path F x u) (g.path F u y) := by
  rw [g.path_delete hf (g.between_walk hb) hw (g.between_sub hb)]
  exact ⟨g.between_sub hb,sdiff_subset,disjoint_sdiff_self_right⟩

omit [Fintype V] [DecidableEq V] in
theorem two_on_ends (hf : g.forest F) (hw : g.walk F x y) (hb : g.between F x u y)
    (hj : g.PairJump F l i j) (hn : l u ≠ 0)
    (hx : l x = 0) (hy : l y = 0) : i ∈ g.path F x y ∧ j ∈ g.path F x y := by
  have he := (PairJump.path g hf hj hw).mp (hx.trans hy.symm)
  have h : i ∈ g.path F x y := by
    by_contra hh
    exact hn ((g.walk_const (g.walk_symm hb)
      (PairJump.avoid g hj (g.path_sub _ _ _) hh (mt he.mpr hh))).trans hx)
  exact ⟨h,he.mp h⟩

omit [Fintype V] [DecidableEq V] in
theorem sub_path_eq (hf : g.forest F) (hw : g.walk Q x y) (hs : Q ⊆ F) :
    g.path Q x y=g.path F x y :=
  Subset.antisymm (g.path_min (g.path_walk hf (g.lift_walk hw hs)) (g.path_min hw hs))
    (g.path_min (g.path_walk (g.forest_sub hf hs) hw) ((g.path_sub _ _ _).trans hs))

omit [Fintype V] [DecidableEq V] in
theorem between_swap (hf : g.forest F) (hw : g.walk F x y) (hb : g.between F x u y) :
    g.between F y u x := by
  rw [between,g.path_symm]
  exact g.walk_trans (g.walk_symm (g.path_walk hf hw)) hb

theorem line_ends {ι : Type} {s : Finset ι} {r : ι → V} (hf : g.forest F)
    (hw : g.walk F a v) (hs : s.Nonempty)
    (hr : ∀ i ∈ s, g.between F a (r i) v) :
    ∃ i ∈ s, ∃ j ∈ s, g.walk F (r i) (r j) ∧
      ∀ b ∈ s, g.between F (r i) (r b) (r j) := by
  obtain ⟨i,hi,h1⟩ := exists_min_image _ (fun i => (g.path F a (r i)).card) hs
  obtain ⟨j,hj,h2⟩ := exists_max_image _ (fun i => (g.path F a (r i)).card) hs
  have hx := g.between_walk (hr _ hi)
  have hy := g.between_walk (hr _ hj)
  refine ⟨i,hi,j,hj,g.walk_trans (g.walk_symm hx) hy,fun b hb => ?_⟩
  exact g.mid_walk hf hx (g.path_sort hw (hr _ hi) (hr _ hb) (h1 _ hb))
    (g.path_sort hw (hr _ hb) (hr _ hj) (h2 _ hb)) (g.between_walk (hr _ hb)) hy

theorem tip_unique (hf : g.forest F) (hi : g.branch F a i) (hj : g.branch F a j)
    (he : g.tip F a i=g.tip F a j) : i=j := by
  apply g.face_unique hf hi
  exact Subset.antisymm ((g.tip_desc hf hi hj.1).mp (he.symm ▸ (g.entrance hf hj).2))
    ((g.tip_desc hf hj hi.1).mp (he ▸ (g.entrance hf hi).2))


end
end R85.Net

