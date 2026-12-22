import RP.SF167.AgesCut
namespace R67.Era.Season
noncomputable section
open Finset Clusters
open scoped Classical
variable {X : Type} [Fintype X] [DecidableEq X] {L : X → ℚ} {s : ℚ}
variable [tune : Precision] {l : Shift}


def debit (L : X → ℚ) (s : ℚ) (l : Shift) (B : Finset X) (x : X) :=
  tiny*L x+(if broken s l (L x) then L x else 0)+(if x ∈ B then L x else 0)

omit [Fintype X] in
theorem paid_cases (hl : ∀ x,0 ≤ L x) (s : ℚ) (l : Shift) (B : Finset X) (x : X) :
    0≤debit L s l B x ∧ tiny*L x ≤ debit L s l B x ∧
    (debit L s l B x<L x → ¬broken s l (L x) ∧ x ∉ B ∧ 0<L x) := by
  have h₁ := hl x
  have h₂ := mul_nonneg tiny_pos.le h₁
  have hn : 0≤(if broken s l (L x) then L x else 0) := by split <;> first | exact h₁ | exact le_rfl
  have hm : 0≤(if x ∈ B then L x else 0) := by split <;> first | exact h₁ | exact le_rfl
  have h : tiny*L x ≤ debit L s l B x :=
    (le_add_of_nonneg_right hn).trans (le_add_of_nonneg_right hm)
  refine ⟨h₂.trans h,h,?_⟩
  intro ht
  refine ⟨fun he => ?_,fun he => ?_,(h₂.trans h).trans_lt ht⟩
  · rw [debit,ite_eq_left he] at ht
    linarith only [ht,hm,h₂]
  rw [debit,ite_eq_left he] at ht
  linarith only [ht,hn,h₂]

omit [Fintype X] in
theorem near_debit (hs : 0<s) (hl : ∀ x,0 ≤ L x) (hq : ∀ x,0<L x → s ≤ L x)
    (B : Finset X) {x y : X} (h : L x ≤ L y)
    (hx : debit L s l B x<L x) (hy : debit L s l B y<L x) :
    generation s l (L x)=generation s l (L y) := by
  obtain ⟨hb,_,h₀⟩ := (paid_cases hl s l B x).2.2 hx
  have h₁ := ((paid_cases hl s l B y).2.1.trans hy.le)
  have h₂ := mul_le_mul_of_nonneg_left h₁ side_pos.le
  rw [←mul_assoc,mul_comm side,side_scale,one_mul] at h₂
  simp only [generation,ite_eq_left (hq x h₀),ite_eq_left (hq y (h₀.trans_le h)),
    band_near hs (hq _ h₀) h h₂ hb]

theorem global_debit {R : X → X → Prop} (hr : Thin univ R) (hs : 0<s)
    (hl : ∀ x,0 ≤ L x) (hq : ∀ x,0<L x → s ≤ L x) :
    ∃ f,Tags univ limit f ∧ ∃ e : X → ℚ,(∀ x,0≤e x) ∧
      (∀ x y,R x y → f x≠f y → min (L x) (L y) ≤ e x ∨ min (L x) (L y) ≤ e y) ∧
      ∑ x,e x ≤ 6*tiny*∑ x,L x := by
  obtain ⟨i,hi⟩ := few_breaks hl s
  obtain ⟨B,f,hf,hg,hb⟩ := divide_labels hr hs hl hq i
  refine ⟨f,hf,debit L s i B,fun x => (paid_cases hl s i B x).1,?_,?_⟩
  · intro x y h he
    by_contra! hh
    obtain ⟨hx,hy⟩ := hh
    have hx' := (paid_cases hl s i B x).2.2 (hx.trans_le (min_le_left ..))
    have hy' := (paid_cases hl s i B y).2.2 (hy.trans_le (min_le_right ..))
    apply he
    refine hg _ _ h ?_ hx'.2.1 hy'.2.1
    rcases le_total (L x) (L y) with hv|hv
    · exact near_debit hs hl hq B hv (hx.trans_le (min_le_left ..)) (hy.trans_le (min_le_left ..))
    exact (near_debit hs hl hq B hv (hy.trans_le (min_le_right ..))
      (hx.trans_le (min_le_right ..))).symm
  unfold debit
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,filter_mem_eq_inter,univ_inter]
  unfold brokenTotal at hi
  rw [←sum_filter] at hi
  linarith only [hi,hb]
end
end R67.Era.Season
