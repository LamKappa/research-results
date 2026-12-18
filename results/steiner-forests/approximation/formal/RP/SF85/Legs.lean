import RP.SF85.MarkedHull
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}


theorem borders (hm : g.marks F a B) (hu : U ∈ g.piecesOf F a B) :
    ∃ i ∈ g.segment F a B U, ∃ j ∈ g.segment F a B U,
      ∀ e ∈ g.segment F a B U, g.face F a j ⊆ g.face F a e ∧ g.face F a e ⊆ g.face F a i := by
  have hn : (g.segment F a B U).Nonempty := by
    obtain ⟨e,he,h1⟩ := mem_image.mp hu
    exact ⟨e,mem_filter.mpr ⟨he,h1⟩⟩
  obtain ⟨i,hi,hmax⟩ := exists_max_image _ (fun e => (g.face F a e).card) hn
  obtain ⟨j,hj,hmin⟩ := exists_min_image _ (fun e => (g.face F a e).card) hn
  refine ⟨i,hi,j,hj,?_⟩
  intro e he
  constructor
  · rcases g.common_face hm hj he with hs|hs
    · exact hs
    exact (eq_of_subset_of_card_le hs (hmin _ he)).symm.subset
  · rcases g.common_face hm he hi with hs|hs
    · exact hs
    exact (eq_of_subset_of_card_le hs (hmax _ he)).symm.subset

theorem face_interval (hf : g.forest F) (hi : g.branch F a i) (hj : g.branch F a j)
    (hij : g.face F a j ⊆ g.face F a i) (he : e ∈ F) :
    e ∈ g.path F (g.heel F a i) (g.tip F a j) ↔
      g.face F a j ⊆ g.face F a e ∧ g.face F a e ⊆ g.face F a i := by
  have h1 := g.walk_symm (g.heel_connected hi).1
  have h2 := g.walk_symm (g.heel_connected hj).2
  have h3 : g.path F a (g.heel F a i) ⊆ g.path F a (g.tip F a j) := by
    intro f h
    have hm := g.path_sub _ _ _ h
    exact (g.in_tip hf hj hm).mpr (hij.trans ((g.in_heel hf hi hm).mp h).1)
  rw [g.path_delete hf h1 h2 h3,mem_sdiff,g.in_tip hf hj he,g.in_heel hf hi he]
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,fun hs => hs.2 h.2⟩⟩
  rcases g.face_nested F a i hi.1 e he with he'|he'|he'
  · exact (by by_contra hn; exact h.2 ⟨he',hn⟩)
  · exact he'
  · have hh := (g.entrance hf hj).2
    exact False.elim (disjoint_left.mp he' (hij hh) (h.1 hh))

/-- Each nonempty common terminal trace is one actual path, including
all of its degree-two old edge IDs. -/
theorem leg (hf : g.forest F) (hm : g.marks F a B) (hu : U ∈ g.piecesOf F a B) :
    ∃ x y, g.walk F a x ∧ g.walk F a y ∧ g.between F a x y ∧
      g.segment F a B U = g.path F x y := by
  obtain ⟨i,hi,j,hj,hb⟩ := g.borders hm hu
  have hi' := g.hull_origin hm (mem_filter.mp hi).1
  have hj' := g.hull_origin hm (mem_filter.mp hj).1
  have h1 := g.walk_symm (g.heel_connected hi').1
  have h2 := g.walk_symm (g.heel_connected hj').2
  have hij := (hb j hj).2
  refine ⟨_,_,h1,h2,g.subset_between hf h1 ?_,?_⟩
  · intro e he
    have hF := g.path_sub _ _ _ he
    exact (g.in_tip hf hj' hF).mpr (hij.trans ((g.in_heel hf hi' hF).mp he).1)
  ext e
  constructor
  · intro he
    exact (g.face_interval hf hi' hj' hij (g.segment_sub _ _ _ _ he)).mpr (hb _ he)
  · intro he
    have h3 := (g.face_interval hf hi' hj' hij (g.path_sub _ _ _ he)).mp he
    exact g.segment_convex hm hj hi h3.1 h3.2

theorem pieces_sum (F : Finset E) (a : V) (B : Finset V) (w : E → ℚ) :
    ∑ U ∈ g.piecesOf F a B, ∑ i ∈ g.segment F a B U, w i =
      ∑ i ∈ g.hull F a B, w i :=
  sum_fiberwise_of_maps_to (g:=g.imprint F a B) (fun _ he => mem_image_of_mem _ he) w

end
end R85.Net

