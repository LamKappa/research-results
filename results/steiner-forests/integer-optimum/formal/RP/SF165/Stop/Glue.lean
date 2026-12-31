import RP.SF165.Stop.Rent

/-! Old groups are arbitrary. Their receipts are counted on the
actual induced relation, and may be strictly higher than the maximum
on their old contacts with the current piece. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {J : Type} [DecidableEq J] {k : Net V J D} {W : Finset J}

theorem glue (hp : ∀ v, 0 ≤ p v) (hm : M ⊆ X) (hs : M ⊆ S)
    (h0 : ∀ x y, g.walk H x y → g.walk Z x y)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, k.walk W x y → g.walk Z x y) :
    rent g Z (X ∪ S) p + rent g H M p ≤ rent g H X p + rent k W S p := by
  obtain ⟨B,hb,hi,he⟩ := realize g Z (X ∪ S) hp
  obtain ⟨L,hl,hi',he'⟩ := realize g H M hp
  let C := L.filter fun v => ∃ x ∈ B ∩ X, g.walk H v x
  have hC : C ⊆ L := filter_subset _ _
  have hB : B \ X ⊆ S := by
    intro v hv
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hv
    exact (mem_union.mp (hb h₁)).resolve_left h₂
  have hX : g.independent H (B ∩ X) := fun _ hu _ hv he =>
    hi _ (mem_inter.mp hu).1 _ (mem_inter.mp hv).1 (h0 _ _ he)
  obtain ⟨hI,hD⟩ := ind_union hX (show g.independent H (L \ C) from
    fun _ hu _ hv => hi' _ (mem_sdiff.mp hu).1 _ (mem_sdiff.mp hv).1) (by
      intro u hu v hv hh
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,u,hu,g.walk_symm hh⟩))
  have hi₁ : k.independent W (B \ X) := fun _ hu _ hv hw =>
    hi _ (mem_sdiff.mp hu).1 _ (mem_sdiff.mp hv).1 (h1 _ (hB hu) _ (hB hv) hw)
  have hi₂ : k.independent W C := by
    intro u hu v hv he
    obtain ⟨hu',x,hx,hux⟩ := mem_filter.mp hu
    obtain ⟨hv',y,hy,hvy⟩ := mem_filter.mp hv
    have ht := h1 _ (hs (hl hu')) _ (hs (hl hv')) he
    have hh : x=y := hi _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1
      (g.walk_trans (g.walk_symm (h0 _ _ hux)) (g.walk_trans ht (h0 _ _ hvy)))
    subst y
    exact hi' _ hu' _ hv' (g.walk_trans hux (g.walk_symm hvy))
  obtain ⟨hi₃,hd₃⟩ := ind_union hi₁ hi₂ (by
    intro u hu v hv hw
    obtain ⟨hv',x,hx,hvx⟩ := mem_filter.mp hv
    have hh := hi _ (mem_sdiff.mp hu).1 _ (mem_inter.mp hx).1
      (g.walk_trans (h1 _ (hB hu) _ (hs (hl hv')) hw) (h0 _ _ hvx))
    exact (mem_sdiff.mp hu).2 (hh.symm ▸ (mem_inter.mp hx).2))
  have hl₀ := lower (union_subset inter_subset_right
    (sdiff_subset.trans (hl.trans hm))) hI p
  have hl₁ := lower (union_subset hB (hC.trans (hl.trans hs))) hi₃ p
  rw [sum_union hD,sum_sdiff_eq_sub hC] at hl₀
  rw [sum_union hd₃] at hl₁
  linarith only [he,he',hl₀,hl₁,sum_inter_add_sum_sdiff B X p]

end
end R65.Stop.NetCost
