import RP.SF165.Rate.Graph.Quarter
import RP.SF167.Rebate

/-! Use a single threshold-greedy basis. The charge is in quarters.
Multiple requests within one protected quotient class are summed before
selection and all of them are backed by that same basis element. -/
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {E M I : Type} [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]
  {v : E → M} {U W : Submodule Bit M} {A : Finset E}

theorem weighted (c : E → ℕ) (w : E → ℚ)
    (hw : ∀ i ∈ A,0 ≤ w i) (h : ∀ B ⊆ A, ∑ i ∈ B,c i ≤ 4*qr v U B) :
    ∃ T ⊆ A, Indep U v T ∧ ∑ i ∈ A,w i*c i ≤ 4*∑ i ∈ T,w i := by
  obtain ⟨T,hs,hi,_,he⟩ := greedy_rank U v w A
  have cost (t : ℚ) : ∑ i ∈ above w A t,(c i:ℚ) ≤ ∑ _i ∈ above w T t,(4:ℚ) := by
    have hA := qr_add v U (above w A t)
    have hB := dim_rows_sup U v (above w T t)
    rw [he t] at hA
    have hh := h (above w A t) (filter_subset _ _)
    have hn : ∑ i ∈ above w A t,c i ≤ (above w T t).card * 4 := by omega
    rw [sum_const,nsmul_eq_mul]
    exact_mod_cast hn
  have ht := level_majorization A T w (fun i => (c i:ℚ)) w (fun _ => 4) hw
    (fun _ hj => hw _ (hs hj)) cost
  rw [← sum_mul,mul_comm] at ht
  exact ⟨T,hs,hi,ht⟩

def Claimable (v : E → M) (U W : Submodule Bit M) (A : Finset I)
    (u : I → M) (w : I → ℚ) (m : I → ℕ) :=
  ∃ S ⊆ A, ∃ B : Finset E,Indep U v B ∧ rows u S ≤ rows v B ⊔ W ∧
    ∑ i ∈ A,w i*m i ≤ 4*∑ i ∈ S,w i

omit [FiniteDimensional Bit M] in
theorem same_row {e : E} {x : M} (h : W.mkQ x = W.mkQ (v e))
    (he : e ∈ A) : x ∈ rows v A ⊔ W := by
  have hv : x - v e ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero,← mkQ_apply,map_sub,h,sub_self]
  exact mem_sup.mpr ⟨_,row_mem v he,_,hv,add_sub_cancel ..⟩

variable [DecidableEq E]

theorem class_purchase {D : Finset I} (u : I → M) (w : I → ℚ) (m : I → ℕ)
    (c : E → ℕ) (r : I → E)
    (hw : ∀ i ∈ D,0 ≤ w i) (hr : ∀ i ∈ D,W.mkQ (u i)=W.mkQ (v (r i)))
    (hm : ∀ i ∈ D,m i ≤ c (r i))
    (ha : ∀ B ⊆ D.image r, ∑ i ∈ B,c i ≤ 4*qr v U B) :
    Claimable v U W D u w m := by
  let w' := fun e => ∑ i ∈ D.filter (fun i => r i=e),w i
  have h₀ (e) (_ : e ∈ D.image r) : 0 ≤ w' e :=
    sum_nonneg fun _ h => hw _ (mem_filter.mp h).1
  obtain ⟨B,hB,hi,hu⟩ := weighted c w' h₀ ha
  let S := D.filter (fun i => r i ∈ B)
  have hs : S ⊆ D := filter_subset _ _
  refine ⟨S,hs,B,hi,rows_le.mpr (fun i h => same_row (hr i (hs h)) (mem_filter.mp h).2),?_⟩
  have h₁ : ∑ i ∈ D,w i*c (r i) = ∑ e ∈ D.image r,w' e*c e := by
    have hf := sum_fiberwise_of_maps_to (s:=D) (t:=D.image r) (g:=r)
      (fun _ h => mem_image_of_mem r h) (fun i => w i*c (r i))
    rw [← hf]
    apply sum_congr rfl
    intro e _
    unfold w'
    rw [sum_mul]
    exact sum_congr rfl fun i h => by rw [(mem_filter.mp h).2]
  have h₂ : ∑ i ∈ S,w i = ∑ e ∈ B,w' e := by
    have hf := sum_fiberwise_of_maps_to (s:=S) (t:=B) (g:=r)
      (fun _ h => (mem_filter.mp h).2) w
    rw [← hf]
    apply sum_congr rfl
    intro e he
    have heq : S.filter (fun i => r i=e) = D.filter (fun i => r i=e) := by
      ext i
      simp only [S,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ he⟩,h.2⟩⟩
    rw [heq]
  rw [h₂]
  exact (sum_le_sum fun i h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm i h))
    (hw _ h)).trans (h₁.trans_le hu)

end
end R65.Rate.Graph
