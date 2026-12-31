import RP.SF167.WideCount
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

structure Schedule (D : Finset R) (part : R → Finset I) (lo : R → I) (Z : Finset I)
    (w : I → ℚ) (y m : R → ℚ) : Prop where
  nonneg : ∀ j ∈ D, 0 ≤ y j
  cheaper : ∀ j ∈ D, ∀ i ∈ part j, w (lo j) ≤ w i
  pos : ∀ j ∈ D, 0 < w (lo j)
  price : ∀ i ∈ D.image lo, (∑ j ∈ D with lo j = i, y j) ≤ w i
  per : ∀ j ∈ D, m j ≤ 4*rate Z part j

namespace Schedule
variable (hs : Schedule D part lo Z w y m) (hF : Data v col A Z D part lo ord)
def normal (lo : R → I) (w : I → ℚ) (y : R → ℚ) (j : R) := y j / w (lo j)
include hs
theorem total (ht : T ⊆ D) :
    ∑ i ∈ T, normal lo w y i ≤ ((T.image lo).card:ℚ) := by
  rw [← sum_fiberwise_of_maps_to (s:=T) (t:=T.image lo)
    (g:=lo) (fun _ h => mem_image_of_mem lo h) (normal lo w y)]
  have h₁ : (∑ _i ∈ T.image lo, (1:ℚ)) = ((T.image lo).card:ℚ) := by simp
  rw [←h₁]
  apply sum_le_sum
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hq : T.filter (fun k => lo k = lo j) ⊆
      D.filter (fun k => lo k = lo j) := filter_subset_filter _ ht
  have h' := sum_le_sum_of_subset_of_nonneg hq
    (fun i hi _ => hs.nonneg _ (mem_filter.mp hi).1)
  have h₀ := h'.trans (hs.price (lo j) (mem_image_of_mem lo (ht hj)))
  have he : (∑ i ∈ T with lo i=lo j, normal lo w y i) =
      (∑ i ∈ T with lo i=lo j, y i) / w (lo j) := by
    simp only [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intro i h
    simp [normal,(mem_filter.mp h).2,div_eq_mul_inv]
  exact he.trans_le ((div_le_one (hs.pos j (ht hj))).mpr h₀)

include hF
theorem density (ht : T ⊆ D) :
    ∑ j ∈ T, m j*y j/w (lo j) ≤ 4*(dim (rows (whole v part) T):ℚ) := by
  let f := whole v part
  let u := rate Z part
  let b : R → ℚ := fun i => (factor Z part i:ℚ)
  obtain ⟨V,hv,ind,eq,span⟩ := greedy_rank ⊥ f u T
  simp only [Indep,sup_bot_eq] at ind eq span
  have hr (t : ℚ) :
      (∑ j ∈ above u T t, normal lo w y j) ≤ ∑ j ∈ above u V t, b j := by
    have subT : above u T t ⊆ D := (show above u T t ⊆ T from filter_subset ..).trans ht
    have sub : above u V t ⊆ above u T t := filter_subset_filter _ hv
    have card := (hF.sub subT).number sub (span t).le
    apply (hs.total subT).trans
    unfold b
    rw [←Nat.cast_sum]
    exact_mod_cast card
  have L := level_majorization T V u (normal lo w y) u b
    (fun i _ => (rate_good Z part i).1.le)
    (fun i _ => (rate_good Z part i).1.le) hr
  have h₁ : (∑ j ∈ V, u j * b j) = V.card := by
    trans ∑ _j ∈ V, (1:ℚ)
    · apply sum_congr rfl
      intro i _
      have hpos : (0:ℚ) < (factor Z part i : ℚ) := by unfold factor; positivity
      exact one_div_mul_cancel hpos.ne'
    · simp
  rw [h₁] at L
  have h₂ : dim (rows (whole v part) T) = V.card := by
    change dim (rows f T) = V.card
    rw [eq,ind]
    simp [dim]
  rw [h₂]
  apply LE.le.trans _ (mul_le_mul_of_nonneg_left L (by norm_num : (0:ℚ) ≤ 4))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  have he := mul_le_mul_of_nonneg_right (hs.per j (ht hj)) (hs.nonneg j (ht hj))
  apply (div_le_div_of_nonneg_right he (hs.pos j (ht hj)).le).trans
  unfold u normal
  exact le_of_eq (by ring)

theorem weighted (hw : ∀ i ∈ A, 0 ≤ w i)
    (L : M →ₗ[Bit] N)
    (hL : faithful L (rows (whole v part) D)) :
    ∃ B ⊆ A, Indep ⊥ (L ∘ v) B ∧
      (∑ j ∈ D, m j*y j)/4 ≤ ∑ i ∈ B, w i := by
  obtain ⟨B,hb,hind,_,hspan⟩ := greedy_rank ⊥ (L ∘ v) w A
  refine ⟨B,hb,hind,?_⟩
  have hd (t : ℚ) : ∑ j ∈ above (w ∘ lo) D t, m j*y j/w (lo j) ≤
      ∑ _i ∈ above w B t, (4:ℚ) := by
    let T := above (w ∘ lo) D t
    have ht : T ⊆ D := filter_subset _ _
    have hm := hs.density hF ht
    have hr : rows (L ∘ whole v part) T ≤ rows (L ∘ v) (above w A t) := by
      apply rows_le.mpr
      intro j hj
      obtain ⟨hj0,hj1⟩ := mem_above.mp hj
      simp only [Function.comp_apply,whole,map_sum]
      apply Submodule.sum_mem
      intro i hi
      exact row_mem (L ∘ v) (mem_above.mpr ⟨hF.roots j hj0 hi,hj1.trans (hs.cheaper j hj0 i hi)⟩)
    have he := hspan t
    simp only [sup_bot_eq] at he
    rw [← map_rows,he] at hr
    have hdim := dim_transport (L:=L) (U:=rows (whole v part) T)
      (fun x hx => hL x (rows_mono _ ht hx))
    have h0 : dim (rows (whole v part) T) ≤ (above w B t).card :=
      hdim.symm.trans_le ((dim_mono hr).trans (dim_rows_le _ _))
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact hm.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h0) (by norm_num))
  have hsum := level_majorization D B (w ∘ lo) (fun i => m i*y i/w (lo i)) w (fun _ => 4)
    (fun j hj => (hs.pos _ hj).le) (fun i hi => hw i (hb hi)) hd
  have eq : (∑ j ∈ D, (w ∘ lo) j * (m j*y j/w (lo j))) = ∑ j ∈ D, m j*y j := by
    apply sum_congr rfl
    intro j hj
    exact mul_div_cancel₀ _ (hs.pos _ hj).ne'
  rw [eq,← sum_mul] at hsum
  linarith only [hsum]

end Schedule
end
end R67.Wide
