import RP.SF85.Legs
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}


theorem path_order (hw : g.walk F a x) (h1 : g.between F a u x) (h2 : g.between F a v x) :
    g.path F a u ⊆ g.path F a v ∨ g.path F a v ⊆ g.path F a u := by
  by_contra! hn
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn.1
  obtain ⟨j,hj,hj'⟩ := not_subset.mp hn.2
  have hu := g.face_path (i:=i) (g.walk_symm (g.between_walk h1))
  have hv := g.face_path (i:=j) (g.walk_symm (g.between_walk h2))
  rcases g.face_chain F a x i j (g.between_sub h1 hi) (g.between_sub h2 hj) hw with hs|hs
  · exact hj' ((g.face_path (g.walk_symm (g.between_walk h1))).mp (hs (hu.mpr hi)))
  exact hi' ((g.face_path (g.walk_symm (g.between_walk h2))).mp (hs (hv.mpr hj)))

theorem path_sort (hw : g.walk F a x) (h1 : g.between F a u x) (h2 : g.between F a v x)
    (hc : (g.path F a u).card ≤ (g.path F a v).card) :
    g.path F a u ⊆ g.path F a v := by
  rcases g.path_order hw h1 h2 with h|h
  · exact h
  exact (eq_of_subset_of_card_le h hc).symm.subset

omit [DecidableEq V] [Fintype V] in
theorem path_loop (F : Finset E) (x : V) : g.path F x x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  exact fun i hi => (g.in_path.mp hi).2 (g.walk_self _ _)

theorem tip_hull (hf : g.forest F) (hm : g.marks F a B) (hi : i ∈ g.hull F a B) :
    g.path F a (g.tip F a i) ⊆ g.hull F a B := by
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp hi
  intro j hj
  exact mem_biUnion.mpr ⟨x,hx,g.path_tip_sub hf (hm x hx) he hj⟩

/-- An off-tree terminal projects to a unique original vertex, including
when some edges have zero length. -/
def Foot (F : Finset E) (a : V) (B : Finset V) (x u : V) :=
  g.walk F a u ∧ g.path F a u = g.path F a x ∩ g.hull F a B

theorem foot_exists (hf : g.forest F) (hm : g.marks F a B) (hx : g.walk F a x) :
    ∃ u, g.Foot F a B x u := by
  let s := g.path F a x ∩ g.hull F a B
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi,hs⟩ := exists_min_image s (fun i => (g.face F a i).card) hn
    obtain ⟨he,hh⟩ := mem_inter.mp hi
    have hb := g.path_origin hx he
    refine ⟨_,g.walk_symm (g.heel_connected hb).2,Subset.antisymm (subset_inter
      (g.path_tip_sub hf hx he) (g.tip_hull hf hm hh)) ?_⟩
    intro j hj
    have hj' := (mem_inter.mp hj).1
    apply (g.in_tip hf hb (g.path_sub _ _ _ hj')).mpr
    rcases g.face_chain F a x i j he hj' hx with h|h
    · exact h
    exact (eq_of_subset_of_card_le h (hs j hj)).symm.subset
  exact ⟨a,g.walk_self _ _,(g.path_loop _ _).trans (not_nonempty_iff_eq_empty.mp hn).symm⟩

omit [Fintype V] [DecidableEq V] in
theorem foot_unique (hf : g.forest F) (h1 : g.Foot F a B x u) (h2 : g.Foot F a B x v) : u=v :=
  g.path_inj hf h1.1 h2.1 (h1.2.trans h2.2.symm)

end
end R85.Net

