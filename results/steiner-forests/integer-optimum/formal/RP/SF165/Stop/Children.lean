import RP.SF167.Laminar

/-! The laminar tree of the *distinct* current traces. Its nodes may
also carry a true winner, or be occupied only by raised prices. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B S X Y U W : Finset V} {x y z r v : V} {e i j : I}
    {C : Finset (Finset V)}

def Inside (C : Finset (Finset V)) (U : Finset V) (v : V) :=
  v ∈ U ∧ ∀ W ∈ C, v ∈ W → U ⊆ W

def sons (C : Finset (Finset V)) (U : Finset V) :=
  C.filter fun W => W ⊂ U ∧ ∀ Z ∈ C, W ⊆ Z → Z ⊂ U → Z ⊆ W

omit [DecidableEq V] in
theorem localize (hc : Nested id C) (hu : U ∈ C) (hx : x ∈ U) :
    ∃ W ∈ C, Inside C W x := by
  obtain ⟨W,hw,hmin⟩ := exists_min_image (C.filter (fun T => x ∈ T)) card
    ⟨U,mem_filter.mpr ⟨hu,hx⟩⟩
  obtain ⟨hw',hx'⟩ := mem_filter.mp hw
  refine ⟨W,hw',hx',?_⟩
  intro Z hz hz'
  rcases hc W hw' Z hz with h|h|h
  · exact h
  · exact (eq_of_subset_of_card_le h (hmin Z (mem_filter.mpr ⟨hz,hz'⟩))).symm.subset
  exact (disjoint_left.mp h hx' hz').elim

omit [DecidableEq V] in
theorem one_location (hu : U ∈ C) (hw : W ∈ C)
    (hx : Inside C U x) (hx' : Inside C W x) : U = W :=
  Subset.antisymm (hx.2 _ hw hx'.1) (hx'.2 _ hu hx.1)

theorem catches (hw : W ∈ C) (hwu : W ⊂ U) :
    ∃ Y ∈ sons C U, W ⊆ Y := by
  let L := C.filter fun T => W ⊆ T ∧ T ⊂ U
  obtain ⟨Y,hy,hmax⟩ := exists_max_image L card
    ⟨W,mem_filter.mpr ⟨hw,Subset.refl _,hwu⟩⟩
  obtain ⟨hy',hwy,hyu⟩ := mem_filter.mp hy
  refine ⟨Y,mem_filter.mpr ⟨hy',hyu,?_⟩,hwy⟩
  intro Z hz hyz hzu
  exact (eq_of_subset_of_card_le hyz (hmax Z
    (mem_filter.mpr ⟨hz,hwy.trans hyz,hzu⟩))).symm.subset

theorem local_or_son (hc : Nested id C) (hu : U ∈ C) (hx : x ∈ U) :
    Inside C U x ∨ ∃ W ∈ sons C U, x ∈ W := by
  obtain ⟨T,ht,hx'⟩ := localize hc hu hx
  by_cases h : U ⊆ T
  · left
    exact ⟨hx,fun Z hz he => h.trans (hx'.2 _ hz he)⟩
  obtain ⟨W,hw,hsub⟩ := catches ht (show T ⊂ U from ⟨hx'.2 _ hu hx,h⟩)
  exact .inr ⟨W,hw,hsub hx'.1⟩

theorem no_son (hx : Inside C U x) (hw : W ∈ sons C U) : x ∉ W := by
  obtain ⟨hw',h₁,_⟩ := mem_filter.mp hw
  exact fun h => h₁.2 (hx.2 _ hw' h)

theorem unanimous (hc : Nested id C) (h0 : ∀ W ∈ C, W.Nonempty)
    (hu : U ∈ C) (hw : W ∈ C) (hx : X ∈ sons C U) (hy : X ∈ sons C W) : U = W := by
  obtain ⟨hxc,hx',hm⟩ := mem_filter.mp hx
  obtain ⟨_,hy',hn⟩ := mem_filter.mp hy
  rcases hc _ hu _ hw with h|h|h
  · by_cases he : W ⊆ U
    · exact Subset.antisymm h he
    exact (hx'.2 (hn U hu hx'.1 ⟨h,he⟩)).elim
  · by_cases he : U ⊆ W
    · exact Subset.antisymm he h
    exact (hy'.2 (hm W hw hy'.1 ⟨h,he⟩)).elim
  obtain ⟨v,hv⟩ := h0 _ hxc
  exact (disjoint_left.mp h (hx'.1 hv) (hy'.1 hv)).elim

theorem count_sons (hc : Nested id C) (h0 : ∀ W ∈ C, W.Nonempty)
    (hs : S ∈ C) (ht : ∀ W ∈ C, W ⊆ S) :
    (∑ U ∈ C, (sons C U).card) + 1 ≤ C.card := by
  have hd : Set.PairwiseDisjoint (↑C : Set (Finset V)) (sons C) :=
    fun _ hu _ hw hne => disjoint_left.mpr (fun _ hx hy =>
      hne (unanimous hc h0 hu hw hx hy))
  have hsub : C.biUnion (sons C) ⊆ C.erase S := by
    intro Y hy
    obtain ⟨U,hu,hh⟩ := mem_biUnion.mp hy
    obtain ⟨hy',h₁,_⟩ := mem_filter.mp hh
    exact mem_erase.mpr ⟨fun he => h₁.2 (he.symm ▸ ht U hu),hy'⟩
  have hb := card_le_card hsub
  rw [card_biUnion hd,card_erase_of_mem hs] at hb
  have hp := card_pos.mpr (show C.Nonempty from ⟨_,hs⟩)
  omega

end
end R65.Stop.Cut
