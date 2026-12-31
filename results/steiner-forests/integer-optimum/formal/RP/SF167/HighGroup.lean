import RP.SF167.CutoffTop
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Z A S J K : Finset ι} {i j : ι}
    {y b : ι → ℚ} {levels sub bottom : Finset ℚ} {t u c δ γ : ℚ}


namespace RootBand
variable {Ω N h : ℕ} {T : ℚ}

structure Cut (Z : Finset ι) (y : ι → ℚ) (T : ℚ) (Ω N : ℕ)
    (K S : Finset ι) (u : ℚ) : Prop where
  bound : K ⊆ Z
  sub : S ⊆ Z
  separated : Disjoint K S
  large : K.card ≤ Ω^N
  start : 0 < u
  upper : u ≤ T
  total : u*K.card ≤ T
  heads : ∀ i ∈ K,u ≤ y i
  rest : ∀ i ∈ S,y i ≤ u/Ω
  loss : ∑ i ∈ Z \ (K ∪ S),y i ≤ prec*T

theorem large_group (hT : 0 < T) (hΩ : 1 ≤ Ω) (hn : 1 ≤ (N:ℚ)*prec)
    (hy : ∀ i ∈ Z,0 < y i) (hs : ∑ i ∈ Z,y i ≤ T) :
    ∃ K S u,Cut Z y T Ω N K S u := by
  obtain ⟨j,hj,h⟩ := choose_top hT hΩ hn hy hs
  let u := top T Ω j
  let K := Z.filter fun i => u < y i
  let S := Z.filter fun i => y i ≤ top T Ω (j+1)
  have hx := top_pos hT hΩ j
  have hK : u*K.card ≤ T := by
    have h0 : ∑ _ ∈ K,u ≤ ∑ i ∈ K,y i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
    rw [sum_const,nsmul_eq_mul,mul_comm] at h0
    exact h0.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ hi _ => (hy _ hi).le)).trans hs)
  have h1 : (K.card:ℚ) ≤ (Ω:ℚ)^j := by
    have ha : 0 < (Ω:ℚ) := by exact_mod_cast (show 0 < Ω from hΩ)
    apply le_of_mul_le_mul_left _ hx
    exact hK.trans_eq (by unfold top;field_simp)
  have hn' : K.card ≤ Ω^j := by exact_mod_cast h1
  refine ⟨K,S,u,filter_subset _ _,filter_subset _ _,?_,
    hn'.trans (Nat.pow_le_pow_right hΩ hj.le),hx,?_,hK,fun i hi => (mem_filter.mp hi).2.le,?_,?_⟩
  · exact disjoint_left.mpr fun i hi hh => (mem_filter.mp hi).2.not_ge
      ((mem_filter.mp hh).2.trans (order hT.le hΩ (Nat.le_succ j)))
  · exact (order hT.le hΩ (Nat.zero_le j)).trans_eq (by simp [top])
  · intro i hi
    unfold u
    rw [←divide]
    exact (mem_filter.mp hi).2
  apply le_trans _ h
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨he,hne⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨he,lt_of_not_ge (fun h => hne (mem_union_right _ (mem_filter.mpr ⟨he,h⟩))),
      le_of_not_gt (fun h => hne (mem_union_left _ (mem_filter.mpr ⟨he,h⟩)))⟩
  exact fun _ hi _ => (hy _ (mem_filter.mp hi).1).le

theorem Cut.trim (h : Cut Z y T Ω N K S u) (hy : ∀ i ∈ Z,0 < y i)
    (h₁ : ∑ i ∈ S \ A,y i ≤ prec*T) :
    ∑ i ∈ Z \ (K ∪ A),y i ≤ 2*prec*T := by
  have hd : Disjoint (Z \ (K ∪ S)) (S \ A) :=
    disjoint_left.mpr fun i hi hh => (mem_sdiff.mp hi).2 (mem_union_right _ (mem_sdiff.mp hh).1)
  have hs : Z \ (K ∪ A) ⊆ Z \ (K ∪ S) ∪ (S \ A) := by
    intro i hi
    simp only [mem_sdiff,mem_union] at hi ⊢
    tauto
  have hv : Z \ (K ∪ S) ∪ (S \ A) ⊆ Z := union_subset sdiff_subset (sdiff_subset.trans h.sub)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ hh _ => (hy _ (hv hh)).le))
  rw [sum_union hd]
  linarith only [h.loss,h₁]
end RootBand

end
end R67.Net
