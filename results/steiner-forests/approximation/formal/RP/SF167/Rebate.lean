import RP.SF167.Contacts
/-! Weighted 1/4 refund at all price levels, without double counting. -/
namespace R67
open Finset Module Submodule
noncomputable section

variable {I K R M N : Type} [DecidableEq I] [DecidableEq K]
  [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
  [AddCommGroup N] [Module Bit N] [FiniteDimensional Bit N]

structure Dues (D : Finset R) (lo hi : R → I) (M₁ : Finset I)
    (w : I → ℚ) (y m : R → ℚ) : Prop where
  positive : ∀ j ∈ D, 0 < w (lo j)
  cheaper : ∀ j ∈ D, w (lo j) ≤ w (hi j)
  time : ∀ j ∈ D, 0 ≤ y j
  below : ∀ j ∈ D, m j ≤ 2
  twice : ∀ j ∈ D, 1 < m j → lo j ∈ M₁ ∧ hi j ∈ M₁
  noReuse : ∀ i ∈ D.image lo, ∑ j ∈ D.filter (fun j => lo j = i), y j ≤ w i

namespace Dues
variable {v : I → M} {col : I → K} {A M₁ : Finset I} {D T : Finset R}
    {lo hi : R → I} {τ w : I → ℚ} {m y : R → ℚ}
    (h : Dues D lo hi M₁ w y m)
open Contacts
def density (lo : R → I) (w : I → ℚ) (m y : R → ℚ) (j : R) :=
  m j * y j / w (lo j)

include h

theorem limit (ht : T ⊆ D) (i : I) (hs : i ∈ nodes T lo hi) :
    ∑ j ∈ T.filter (fun j => lo j=i), density lo w m y j ≤
      1 + if i ∈ nodes (double T lo hi M₁) lo hi then 1 else 0 := by
  let b : ℚ := 1 + if i ∈ nodes (double T lo hi M₁) lo hi then 1 else 0
  have hb : 0 ≤ b := by unfold b; split <;> norm_num
  have hw : 0 < w i := by
    obtain ⟨j,hj,hj'⟩ := member hs
    rcases hj' with h'|h'
    · rw [h']; exact h.positive _ (ht hj)
    · rw [h']; exact (h.positive _ (ht hj)).trans_le (h.cheaper _ (ht hj))
  have hc : ∑ j ∈ T.filter (fun j => lo j=i), y j ≤ w i := by
    by_cases hh : i ∈ D.image lo
    · apply le_trans _ (h.noReuse i hh)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ht)
        fun j hj _ => h.time _ (mem_filter.mp hj).1
    · have h0 : T.filter (fun j => lo j=i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨h1,h2⟩ := mem_filter.mp hj
        exact hh (mem_image.mpr ⟨j,ht h1,h2⟩)
      rw [h0,sum_empty]
      exact hw.le
  change _ ≤ b
  apply le_of_mul_le_mul_right _ hw
  rw [sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc hb)
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  have hm : m j ≤ b := by
    by_cases hj' : 1 < m j
    · have hu := h.twice _ (ht h1) hj'
      have he : i ∈ nodes (double T lo hi M₁) lo hi := by
        rw [← h2]
        exact at_left _ _ (mem_filter.mpr ⟨h1,hu⟩)
      unfold b
      rw [ite_eq_left he,one_add_one_eq_two]
      exact h.below _ (ht h1)
    · unfold b
      split <;> linarith
  rw [density,h2,div_mul_cancel₀ _ hw.ne']
  exact mul_le_mul_of_nonneg_right hm (h.time _ (ht h1))

theorem price_level (ht : T ⊆ D) (hF : Contacts v col A D lo hi M₁ τ) :
    ∑ j ∈ T, density lo w m y j ≤ 4*(dim (rows (pairSum v lo hi) T):ℚ) := by
  have h1 := sum_le_sum (s:=nodes T lo hi) (h.limit ht)
  rw [sum_fiberwise_of_maps_to (fun _ hj => at_left lo hi hj),
    sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole] at h1
  let O := nodes (double T lo hi M₁) lo hi
  have ho : O ⊆ nodes T lo hi := fun _ hm => (mem_inter.mp (double_mark hm)).1
  have he : (nodes T lo hi).filter (fun i => i ∈ O) = O := by
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨ho h,h⟩⟩
  rw [he] at h1
  exact h1.trans (by exact_mod_cast hF.count ht)


/-- Every threshold inequality is witnessed by the same basis, not by
a separate set of redeemable edges for each record or threshold. -/
theorem quarter (hF : Contacts v col A D lo hi M₁ τ)
    (hw : ∀ i ∈ A, 0 ≤ w i)
    (L : M →ₗ[Bit] N)
    (hL : ∀ x ∈ rows (pairSum v lo hi) D, L x = 0 → x = 0) :
    ∃ B ⊆ A, Indep ⊥ (L ∘ v) B ∧
      (∑ j ∈ D, m j*y j)/4 ≤ ∑ i ∈ B, w i := by
  obtain ⟨B,hb,hind,_,hspan⟩ := greedy_rank ⊥ (L ∘ v) w A
  refine ⟨B,hb,hind,?_⟩
  have hd (t : ℚ) : ∑ j ∈ above (w ∘ lo) D t, density lo w m y j ≤
      ∑ _i ∈ above w B t, (4:ℚ) := by
    let T := above (w ∘ lo) D t
    have ht : T ⊆ D := filter_subset _ _
    have hm := h.price_level ht hF
    have hr : rows (L ∘ pairSum v lo hi) T ≤ rows (L ∘ v) (above w A t) := by
      apply rows_le.mpr
      intro j hj
      obtain ⟨hj0,hj1⟩ := mem_above.mp hj
      obtain ⟨ha,hb'⟩ := hF.ends j hj0
      have hl : lo j ∈ above w A t := mem_above.mpr ⟨ha,hj1⟩
      have hh : hi j ∈ above w A t := mem_above.mpr ⟨hb',hj1.trans (h.cheaper j hj0)⟩
      simp only [Function.comp_apply,pairSum,map_add]
      exact Submodule.add_mem _ (row_mem (L ∘ v) hl) (row_mem (L ∘ v) hh)
    have he := hspan t
    simp only [sup_bot_eq] at he
    rw [← map_rows,he] at hr
    have hdim := dim_transport (L:=L) (U:=rows (pairSum v lo hi) T)
      (fun x hx => hL x (rows_mono _ ht hx))
    have h0 : dim (rows (pairSum v lo hi) T) ≤ (above w B t).card :=
      hdim.symm.trans_le ((dim_mono hr).trans (dim_rows_le _ _))
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact hm.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h0) (by norm_num))
  have hsum := level_majorization D B (w ∘ lo) (density lo w m y) w (fun _ => 4)
    (fun j hj => (h.positive _ hj).le) (fun i hi => hw i (hb hi)) hd
  have eq : ∑ j ∈ D, (w ∘ lo) j * density lo w m y j = ∑ j ∈ D, m j*y j := by
    apply sum_congr rfl
    intro j hj
    exact mul_div_cancel₀ _ (h.positive _ hj).ne'
  rw [eq,← sum_mul] at hsum
  linarith only [hsum]

end Dues
end
end R67
