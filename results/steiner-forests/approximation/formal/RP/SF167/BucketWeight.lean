import RP.SF167.Peel
namespace R67.Clusters
noncomputable section
open Finset
open scoped Classical
variable {X : Type} [DecidableEq X] {A S L B : Finset X} {x y z : X} {K : ℕ} {R : X → X → Prop}

namespace Fan
variable {a : Fan S}

variable {w : X → ℚ} {L₀ δ : ℚ}
theorem weighted (a : Fan S) (h : A ⊆ S) (hk : 1≤K) (hd : 0 ≤ δ)
    (hL : L₀ ≤ δ*K) (hw : ∀ x ∈ A, 0 ≤ w x)
    (hclose : ∀ x ∈ A,∀ y ∈ A,w x ≤ L₀*w y) :
    ∃ B ⊆ A,∃ f,Tags A K f ∧ a.keeps A B f ∧ ∑ x ∈ B,w x ≤ 4*δ*∑ x ∈ A,w x := by
  obtain ⟨B,hB,f,hf,he,hc⟩ := a.divide hk h
  refine ⟨B,hB,f,hf,he,?_⟩
  rcases A.eq_empty_or_nonempty with h'|hne
  · have hh : B=∅ := Subset.antisymm (h' ▸ hB) (empty_subset _)
    simp [hh,h']
  obtain ⟨y,hy,hmin⟩ := exists_min_image _ w hne
  calc
    _ ≤ ∑ _ ∈ B,δ*(K:ℚ)*w y := sum_le_sum fun x hx =>
       (hclose x (hB hx) y hy).trans (mul_le_mul_of_nonneg_right hL (hw y hy))
    _ = ((B.card:ℚ)*K)*(δ*w y) := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ 4*(A.card:ℚ)*(δ*w y) := mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (mul_nonneg hd (hw y hy))
    _ = 4*δ*∑ _ ∈ A,w y := by rw [sum_const,nsmul_eq_mul];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hmin) (by positivity)

variable {I : Type} {l : X → I}
def Covered (a : Fan S) (A : Finset X) (l : X → I) (w : X → ℚ) (K : ℕ) (δ : ℚ) :=
  ∃ B ⊆ A,∃ f,Tags A K f ∧
    (∀ x ∈ A,∀ y ∈ A,y ∈ a.later x → l x=l y → x ∉ B → y ∉ B → f x=f y) ∧
    ∑ x ∈ B,w x ≤ 4*δ*∑ x ∈ A,w x

theorem Covered.add {U : Finset X}
    (h₁ : a.Covered A l w K δ) (h₂ : a.Covered U l w K δ)
    (hsep : ∀ x ∈ A,∀ y ∈ U,l x≠l y) : a.Covered (A∪U) l w K δ := by
  have h₃ : Disjoint A U := disjoint_left.mpr (fun x hx hu => hsep x hx x hu rfl)
  obtain ⟨B,hB,f,hf,hg,hh⟩ := h₁
  obtain ⟨L,hL,p,hp,hq,hr⟩ := h₂
  refine ⟨B∪L,union_subset_union hB hL,_,hf.paste_ok hp h₃,?_,?_⟩
  · intro x hx y hy he hxy hx₀ hy₀
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
    · rw [paste_on _ _ hx,paste_on _ _ hy]
      exact hg _ hx _ hy he hxy (fun h => hx₀ (mem_union_left _ h)) (fun h => hy₀ (mem_union_left _ h))
    · exact (hsep x hx y hy hxy).elim
    · exact (hsep y hy x hx hxy.symm).elim
    rw [paste_off _ _ (disjoint_right.mp h₃ hx),paste_off _ _ (disjoint_right.mp h₃ hy)]
    exact hq _ hx _ hy he hxy (fun h => hx₀ (mem_union_right _ h)) (fun h => hy₀ (mem_union_right _ h))
  rw [sum_union (h₃.mono hB hL),sum_union h₃,mul_add]
  exact add_le_add hh hr

end Fan
end
end R67.Clusters
