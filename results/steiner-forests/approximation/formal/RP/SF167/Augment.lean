import RP.SF167.Spread
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}


theorem spread_union (F I : Finset E) (S : Finset V) :
    g.spread F S ≤ g.spread (F ∪ I) S + I.card := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have h := g.spread_insert (F ∪ I) S i
    rw [union_insert,card_insert_of_notMem hi]
    omega

/-- A forest supplement spanning all suggested endpoints. The inequality
holds simultaneously on every superset of the endpoint list. -/
theorem supplement (F : Finset E) (h : ∀ i ∈ I, (g.ends i).1 ∈ U ∧ (g.ends i).2 ∈ U) :
    ∃ K ⊆ I, (∀ i ∈ I, g.walk (F ∪ K) (g.ends i).1 (g.ends i).2) ∧
      ∀ S, U ⊆ S → K.card + g.spread (F ∪ K) S ≤ g.spread F S := by
  induction I using Finset.induction_on with
  | empty => exact ⟨∅,Subset.refl _,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨K,hK,hw,hc⟩ := ih (fun j hj => h _ (mem_insert_of_mem hj))
    by_cases he : g.walk (F ∪ K) (g.ends i).1 (g.ends i).2
    · refine ⟨K,hK.trans (subset_insert _ _),?_,hc⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|h'
      · exact he
      · exact hw _ h'
    refine ⟨insert i K,insert_subset_insert _ hK,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h'
      · exact g.walk_edge (mem_union_right _ (mem_insert_self _ _))
      exact g.lift_walk (hw _ h') (union_subset_union (Subset.refl _) (subset_insert _ _))
    · intro S hs
      obtain ⟨hu,hv⟩ := h _ (mem_insert_self _ _)
      have hlt := g.spread_strict (subset_insert i (F ∪ K)) (hs hu) (hs hv) he
        (g.walk_edge (mem_insert_self _ _))
      have hle := hc S hs
      rw [card_insert_of_notMem (fun h' => hi (hK h')),union_insert]
      omega

theorem groups_paired (h : ∀ x ∈ S, ∃ y ∈ S, x ≠ y ∧ g.walk F x y) :
    2 * g.spread F S ≤ S.card := by
  let Z := S.image (g.block F)
  have h2 (U) (hu : U ∈ Z) : 2 ≤ (S.filter fun x => g.block F x = U).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,hne,hw⟩ := h _ hx
    have hs : {x,y} ⊆ S.filter fun v => g.block F v = g.block F x :=
      insert_subset (mem_filter.mpr ⟨hx,rfl⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,(g.block_eq.mpr hw).symm⟩))
    simpa [hne] using card_le_card hs
  have hs := sum_le_sum h2
  have he := sum_fiberwise_of_maps_to (s:=S) (t:=Z) (g:=g.block F)
    (fun _ hx => mem_image_of_mem _ hx) (fun _ => (1:ℕ))
  simp at hs he
  unfold spread
  change 2 * Z.card ≤ _
  omega

theorem spread_load (S : Finset V) (F : Finset E) :
    g.spread F S = ((g.parts F).filter fun U => (S ∩ U).Nonempty).card := by
  unfold spread
  congr 1
  ext U
  constructor
  · intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨g.mem_parts _ _,x,mem_inter.mpr ⟨hx,g.block_self _ _⟩⟩
  · intro hu
    obtain ⟨hs,x,hx⟩ := mem_filter.mp hu
    exact mem_image.mpr ⟨x,(mem_inter.mp hx).1,
      ((g.eq_of_in_part hs x).mp (mem_inter.mp hx).2).symm⟩

end
end R67.Net
