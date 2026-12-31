import RP.SF165.Rate.Graph.Code

namespace R65.Rate.Graph
open R67 Finset Submodule Module
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]

def qr (v : E → M) (U : Submodule Bit M) (A : Finset E) := dim (rows (U.mkQ ∘ v) A)

theorem subtype_rows (v : E → M) (A : Finset E) :
    rows (fun i : ↥A => v i.val) univ = rows v A := by
  apply le_antisymm
  · exact rows_le.mpr fun i _ => row_mem _ i.property
  exact rows_le.mpr fun i hi => row_mem (fun j : ↥A => v j.val) (mem_univ (⟨i,hi⟩ : ↥A))

section
variable [FiniteDimensional Bit M]
theorem qr_add (v : E → M) (U : Submodule Bit M) (A : Finset E) :
    qr v U A + dim U = dim (rows v A ⊔ U) := by
  unfold qr
  rw [←map_rows]
  exact dim_quot _ _

theorem qr_anti (v : E → M) {U W : Submodule Bit M} (h : U ≤ W) (A : Finset E) :
    qr v W A ≤ qr v U A := by
  have h₁ := qr_add v U A
  have h₂ := qr_add v W A
  have h₃ := finrank_sup_add_finrank_inf_eq (rows v A) U
  have h₄ := finrank_sup_add_finrank_inf_eq (rows v A) W
  have h₅ := dim_mono (inf_le_inf (le_refl (rows v A)) h)
  unfold dim at *
  omega

theorem qr_split [DecidableEq E] (v : E → M) (U : Submodule Bit M) (A B : Finset E) :
    qr v U (A ∪ B) = qr v (rows v B ⊔ U) A + qr v U B := by
  have h₁ := qr_add v U (A ∪ B)
  have h₂ := qr_add v (rows v B ⊔ U) A
  have h₃ := qr_add v U B
  rw [rows_union,sup_assoc] at h₁
  omega
end

variable [Fintype E]

def Ends.active (G : Ends V E) := G.verts.filter (fun i => gate G.a G.b i ≠ 0)

theorem Ends.dim_bound (G : Ends V E) (v : E → M)
    (back : ∀ w ∈ (combine v).ker, ∃ t : V → Bit, ∀ i, w i=t (G.a i)-t (G.b i)) :
    Fintype.card E ≤ dim (rows v univ) ∨
      Fintype.card E + 1 ≤ dim (rows v univ)+G.active.card := by
  let B := gate G.a G.b
  have hs (t : V → Bit) :
      (∑ x ∈ G.active, t x • B x) = (fun i => t (G.a i)-t (G.b i)) := by
    rw [←gate_sum G.a G.b G.verts G.a_mem G.b_mem t]
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have he : B i = 0 := by
      by_contra h
      exact hn (mem_filter.mpr ⟨hi,h⟩)
    rw [he,smul_zero]
  have hu : (combine v).ker ≤ rows B G.active := by
    intro w hw
    obtain ⟨t,ht⟩ := back _ hw
    rw [funext ht,← hs t]
    exact sum_rows _ _ _
  have he := (combine v).finrank_range_add_finrank_ker
  rw [combine_range,finrank_pi] at he
  rcases G.active.eq_empty_or_nonempty with h|⟨x,hx⟩
  · left
    have h₀ := (dim_mono hu).trans (dim_rows_le _ _)
    rw [h,card_empty] at h₀
    unfold dim at *
    omega
  right
  have h₀ : ∑ i ∈ G.active,B i = 0 := by
    change ∑ i ∈ G.active,B i = (fun _ : E => (0:Bit))
    simpa using hs (fun _ => 1)
  have hx' : B x ∈ rows B (G.active.erase x) := by
    have ht := sum_erase_add G.active B hx
    rw [h₀] at ht
    rw [←opposite.mp ht]
    exact sum_mem fun _ hi => row_mem _ hi
  have hb : (combine v).ker ≤ rows B (G.active.erase x) := by
    refine hu.trans (rows_le.mpr ?_)
    intro i hi
    by_cases h : i=x
    · subst i; exact hx'
    exact row_mem _ (mem_erase.mpr ⟨h,hi⟩)
  have h₁ := (dim_mono hb).trans (dim_rows_le _ _)
  rw [card_erase_of_mem hx] at h₁
  have hp := card_pos.mpr (show G.active.Nonempty from ⟨x,hx⟩)
  unfold dim at *
  omega

end
end R65.Rate.Graph
