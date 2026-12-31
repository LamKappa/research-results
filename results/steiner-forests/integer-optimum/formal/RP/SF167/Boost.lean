import RP.SF167.VisibleLo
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

def bonus (m : ℚ) := (77/100)*m+(23/100)*(4/3)
theorem bonus_closed {m : ℚ} (h : 0 ≤ m) (ht : m ≤ 4) :
    0 ≤ bonus m ∧ bonus m ≤ 4 := by
  unfold bonus
  constructor <;> linarith only [h,ht]

namespace Schedule
variable (hs : Schedule D part lo Z w y m) (hF : Data v col A Z D part lo ord)
include hs hF

theorem bonus_density (hP : Public v D part lo) {a : R → ℚ}
    (haug : ∀ j ∈ D,a j ≤ bonus (m j)) (ht : T ⊆ D) :
    ∑ j ∈ T, a j*y j/w (lo j) ≤ 4*(dim (rows (whole v part) T):ℚ) := by
  have h₁ := hs.density hF ht
  have h₂ : (∑ i ∈ T, normal lo w y i) ≤ 3*(dim (rows (whole v part) T):ℚ) :=
    (hs.total ht).trans (by exact_mod_cast hP T ht)
  have h₃ : (∑ j ∈ T, a j*y j/w (lo j)) ≤
      77/100*(∑ j ∈ T, m j*y j/w (lo j)) + (23/100*(4/3))*∑ j ∈ T,normal lo w y j := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (haug j (ht hj)) (hs.nonneg j (ht hj))) (hs.pos j (ht hj)).le).trans
    unfold bonus normal
    exact le_of_eq (by ring)
  linarith only [h₁,h₂,h₃]

theorem boost_weighted {a : R → ℚ} (haug : ∀ j ∈ D,a j ≤ bonus (m j)) (hP : Public v D part lo) (hw : ∀ i ∈ A, 0 ≤ w i)
    (L : M →ₗ[Bit] N)
    (hL : faithful L (rows (whole v part) D)) :
    ∃ B ⊆ A, Indep ⊥ (L ∘ v) B ∧
      (∑ j ∈ D, a j*y j)/4 ≤ ∑ i ∈ B, w i := by
  obtain ⟨B,hb,hind,_,hspan⟩ := greedy_rank ⊥ (L ∘ v) w A
  refine ⟨B,hb,hind,?_⟩
  have hd (t : ℚ) : ∑ j ∈ above (w ∘ lo) D t, a j*y j/w (lo j) ≤
      ∑ _i ∈ above w B t, (4:ℚ) := by
    let T := above (w ∘ lo) D t
    have ht : T ⊆ D := filter_subset _ _
    have hm := hs.bonus_density hF hP haug ht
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
  have hsum := level_majorization D B (w ∘ lo) (fun i => a i*y i/w (lo i)) w (fun _ => 4)
    (fun j hj => (hs.pos _ hj).le) (fun i hi => hw i (hb hi)) hd
  have eq : (∑ j ∈ D, (w ∘ lo) j * (a j*y j/w (lo j))) = ∑ j ∈ D, a j*y j := by
    apply sum_congr rfl
    intro j hj
    exact mul_div_cancel₀ _ (hs.pos _ hj).ne'
  rw [eq,← sum_mul] at hsum
  linarith only [hsum]


end Schedule
end
end R67.Wide
