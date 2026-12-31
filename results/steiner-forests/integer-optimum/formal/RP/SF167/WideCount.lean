import RP.SF167.TierSelect
/-! A mixed event may touch any number of disjoint true components. -/
namespace R67.Wide
open Finset Module Submodule
noncomputable section
open scoped Classical
variable {I O K R M N : Type} [DecidableEq I] [DecidableEq K]
    [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
    [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]
    {v : I → M} {col : I → K} {A Z : Finset I} {D T B : Finset R}
    {part : R → Finset I} {lo : R → I}
    {w : I → ℚ} {m y : R → ℚ} [LinearOrder O] {ord : I → O}

def whole (v : I → M) (part : R → Finset I) (i : R) := ∑ z ∈ part i, v z

def factor (Z : Finset I) (part : R → Finset I) (j : R) :=
  (1:ℕ)+2*(part j \ Z).card

def rate (Z : Finset I) (part : R → Finset I) (j : R) : ℚ :=
  1/(factor Z part j:ℚ)

theorem rate_good (Z : Finset I) (part : R → Finset I) (j : R) :
    0 < rate Z part j ∧ rate Z part j ≤ 1 := by
  unfold rate
  have h : (1:ℚ) ≤ factor Z part j := by
    exact_mod_cast (show 1 ≤ factor Z part j by unfold factor; omega)
  have h' : 0 < (factor Z part j:ℚ) := zero_lt_one.trans_le h
  exact ⟨one_div_pos.mpr h',(div_le_one h').mpr h⟩

structure Data (v : I → M) (col : I → K) (A Z : Finset I) (D : Finset R)
    (part : R → Finset I) (lo : R → I) (ord : I → O) : Prop extends Factors v col A where
  mark : Set.InjOn col Z
  roots : ∀ j ∈ D, part j ⊆ A
  first : ∀ j ∈ D, lo j ∈ part j
  uniq : ∀ j ∈ D, Set.InjOn col (part j)
  ordered : ∀ j ∈ D, ∀ i ∈ part j, i ≠ lo j → ord (lo j) < ord i

namespace Data
variable (a : Data v col A Z D part lo ord)
include a

omit [FiniteDimensional Bit M] [DecidableEq I] in
theorem sub (ht : T ⊆ D) : Data v col A Z T part lo ord :=
  ⟨a.toFactors,a.mark,fun _ h => a.roots _ (ht h),fun _ h => a.first _ (ht h),
    fun _ h => a.uniq _ (ht h),fun _ h => a.ordered _ (ht h)⟩

omit [FiniteDimensional Bit M] in
theorem inside : D.biUnion part ⊆ A := by
  intro i hi
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
  exact a.roots _ hj h

theorem drop_top :
    dim (rows v (D.biUnion part))+(D.image lo).card ≤
      dim (rows (whole v part) D)+(D.biUnion part).card := by
  let U := D.biUnion part
  let L := D.image lo
  let X := rows (whole v part) D ⊔ rows v (U \ L)
  have hs : rows v U ≤ X := by
    apply rows_le.mpr
    intro i hi
    by_contra hn
    let S := U.filter (fun z => v z ∉ X)
    obtain ⟨z,hz,hmax⟩ := S.exists_max_image ord ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
    obtain ⟨hu,hh⟩ := mem_filter.mp hz
    have hh' : z ∈ L := by
      by_contra h
      exact hh ((show rows v (U \ L) ≤ X from le_sup_right)
        (row_mem v (mem_sdiff.mpr ⟨hu,h⟩)))
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh'
    have hp : whole v part j ∈ X :=
      (show rows (whole v part) D ≤ X from le_sup_left) (row_mem _ hj)
    have hq : ∑ i ∈ (part j).erase (lo j), v i ∈ X := by
      apply Submodule.sum_mem
      intro k hk
      obtain ⟨hn',ht⟩ := mem_erase.mp hk
      by_contra h
      exact (a.ordered j hj k ht hn').not_ge
        (hmax k (mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,hj,ht⟩,h⟩))
    unfold whole at hp
    rw [←sum_erase_add _ _ (a.first j hj)] at hp
    exact hh (by simpa using X.sub_mem hp hq)
  have h1 := (dim_mono hs).trans (dim_sup_le _ _)
  have h2 := dim_rows_le v (U \ L)
  have h3 : L ⊆ U := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨j,hj,a.first _ hj⟩
  have h4 := card_sdiff_add_card_eq_card h3
  change dim (rows v U)+L.card ≤ _+U.card
  omega

omit [FiniteDimensional Bit M] in
theorem retain (hb : B ⊆ D)
    (hs : rows (whole v part) D ≤ rows (whole v part) B) :
    rows v (D.biUnion part) ≤ rows v (B.biUnion part) := by
  apply rows_le.mpr
  intro z hz
  obtain ⟨L,hL⟩ := a.project (col z)
  have h' : rows (whole v part) B ≤ (rows v (B.biUnion part)).comap L := by
    apply rows_le.mpr
    intro i hi
    rw [mem_comap,whole,map_sum]
    apply Submodule.sum_mem
    intro x hx
    rw [hL x (a.roots i (hb hi) hx)]
    split
    · exact row_mem _ (mem_biUnion.mpr ⟨i,hi,hx⟩)
    · exact zero_mem _
  obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
  have he := Submodule.mem_comap.mp (h' (hs (row_mem (whole v part) hj)))
  rw [whole,map_sum, sum_eq_single z] at he
  · rwa [hL _ (a.roots _ hj hz),ite_eq_left rfl] at he
  · intro i hi h
    rw [hL _ (a.roots _ hj hi),ite_eq_right (fun e => h (a.uniq _ hj hi hz e))]
  · exact fun h => (h hz).elim

theorem number (hb : B ⊆ D)
    (hs : rows (whole v part) D ≤ rows (whole v part) B) :
    (D.image lo).card ≤ ∑ j ∈ B, factor Z part j := by
  have he := a.drop_top
  have hn := (dim_mono (a.retain hb hs)).trans (dim_rows_le _ _)
  have ha := (dim_mono hs).trans (dim_rows_le _ _)
  have hi := (a.toFactors.mono a.inside).mass_bound
    (inter_subset_left (s₁:=D.biUnion part) (s₂:=Z)) (a.mark.mono
      (fun _ h => (mem_inter.mp h).2))
  have hc : (B.biUnion part).card ≤ (D.biUnion part ∩ Z).card +
      ∑ i ∈ B, (part i \ Z).card := by
    have hu : B.biUnion part ⊆ (D.biUnion part ∩ Z) ∪ B.biUnion (fun i => part i \ Z) := by
      intro j hj
      obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
      by_cases h : j ∈ Z
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hb hi,hj⟩,h⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hj,h⟩⟩)
    exact (card_le_card hu).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
  simp only [factor,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  omega

end Data
end
end R67.Wide
