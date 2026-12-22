import RP.SF167.Rebate
/-! Acyclic orientation and three levels of marked endpoints. The image
of the lower endpoint omits at least one class in each component. -/
namespace R67.Tier
noncomputable section
open Finset Module Submodule Contacts
open scoped Classical
variable {I K R M N O : Type} [DecidableEq I] [DecidableEq K]
    [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
    [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]
    {v : I → M} {col : I → K} {A Z : Finset I} {D T B : Finset R} {lo hi : R → I}
    {w : I → ℚ} {m y : R → ℚ} [LinearOrder O] {ord : I → O}


structure Across (v : I → M) (col : I → K) (A Z : Finset I)
    (D : Finset R) (lo hi : R → I) (ord : I → O) : Prop extends Factors v col A where
  mark : Set.InjOn col Z
  ends : ∀ j ∈ D, lo j ∈ A ∧ hi j ∈ A
  other : ∀ j ∈ D, col (lo j) ≠ col (hi j)
  increasing : ∀ j ∈ D, ord (lo j) < ord (hi j)

namespace Across
variable (a : Across v col A Z D lo hi ord)
include a
omit [FiniteDimensional Bit M] [DecidableEq I] in
theorem mono (h : T ⊆ D) : Across v col A Z T lo hi ord :=
  ⟨a.toFactors,a.mark,fun _ hi => a.ends _ (h hi),fun _ hi => a.other _ (h hi),
    fun _ hi => a.increasing _ (h hi)⟩

omit [FiniteDimensional Bit M] in
theorem included : nodes D lo hi ⊆ A := by
  intro x hx
  obtain ⟨i,hi,rfl|rfl⟩ := member hx
  · exact (a.ends _ hi).1
  exact (a.ends _ hi).2

theorem omit_top : dim (rows v (nodes D lo hi)) + (D.image lo).card ≤
    dim (rows (pairSum v lo hi) D) + (nodes D lo hi).card := by
  let U := nodes D lo hi
  let L := D.image lo
  let X := rows (pairSum v lo hi) D ⊔ rows v (U \ L)
  have span : rows v U ≤ X := by
    apply rows_le.mpr
    intro i hmem
    by_contra hm
    let S := U.filter (fun j => v j ∉ X)
    have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨hmem,hm⟩⟩
    obtain ⟨x,hx,hmax⟩ := S.exists_max_image ord hn
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    have hx0 : x ∈ L := by
      by_contra hl
      exact hx2 ((show rows v (U \ L) ≤ X from le_sup_right)
        (row_mem v (mem_sdiff.mpr ⟨hx1,hl⟩)))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx0
    have ht : v (hi j) ∈ X := by
      by_contra h
      exact (a.increasing _ hj).not_ge (hmax _ (mem_filter.mpr ⟨at_right _ _ hj,h⟩))
    have hp : pairSum v lo hi j ∈ X :=
      (show rows (pairSum v lo hi) D ≤ X from le_sup_left) (row_mem _ hj)
    apply hx2
    have h := X.sub_mem hp ht
    simpa only [pairSum,add_sub_cancel_right] using h
  have h1 := (dim_mono span).trans (dim_sup_le _ _)
  have h2 := dim_rows_le v (U \ L)
  have h3 : L ⊆ U := subset_union_left
  have h4 := card_sdiff_add_card_eq_card h3
  change dim (rows v U)+L.card ≤ _ + U.card
  omega

omit [FiniteDimensional Bit M] in
theorem span_nodes (hb : B ⊆ D)
    (hs : rows (pairSum v lo hi) D ≤ rows (pairSum v lo hi) B) :
    rows v (nodes D lo hi) ≤ rows v (nodes B lo hi) := by
  apply rows_le.mpr
  intro x hx
  obtain ⟨L,hL⟩ := a.project (col x)
  have hs' : rows (pairSum v lo hi) B ≤ (rows v (nodes B lo hi)).comap L := by
    apply rows_le.mpr
    intro i h
    obtain ⟨h1,h2⟩ := a.ends i (hb h)
    rw [mem_comap,pairSum,map_add,hL _ h1,hL _ h2]
    apply Submodule.add_mem
    · split
      · exact row_mem _ (at_left _ _ h)
      exact Submodule.zero_mem _
    split
    · exact row_mem _ (at_right _ _ h)
    exact Submodule.zero_mem _
  obtain ⟨j,hj,hxj⟩ := member hx
  have hp := Submodule.mem_comap.mp (hs' (hs (row_mem (pairSum v lo hi) hj)))
  obtain ⟨h1,h2⟩ := a.ends _ hj
  rcases hxj with rfl|rfl
  · rwa [pairSum,map_add,hL _ h1,hL _ h2,ite_eq_left rfl,ite_eq_right (a.other j hj).symm,
      add_zero] at hp
  rwa [pairSum,map_add,hL _ h1,hL _ h2,ite_eq_left rfl,ite_eq_right (a.other j hj),zero_add] at hp
end Across
end
end R67.Tier
