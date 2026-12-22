import RP.SF167.Substitution
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}


omit [DecidableEq V] [Fintype V] in
theorem one_premium {K L : Finset V} (hu : ∀ x ∈ U, d x ≤ p x)
    (hk : K ⊆ U) (h1 : K.card ≤ 1) (hl : L ⊆ U) (hs : L ⊆ S) :
    (∑ x ∈ K, p x) + peak d L ≤ peak p U + (∑ _x ∈ K, peak d S) := by
  rcases K.eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,sum_empty,sum_empty,add_zero,zero_add]
    exact peak_le (peak_nn _ _) (fun y hy => (hu _ (hl hy)).trans (le_peak _ (hl hy)))
  · have hb : peak d L ≤ peak d S :=
      peak_le (peak_nn _ _) (fun y hy => le_peak _ (hs hy))
    exact add_le_add (peak_one p hk h1) (hb.trans
      (single_le_sum (f:=fun _ => peak d S) (fun _ _ => peak_nn _ _) hx))

theorem charge_part (hf : g.Stable F p) (h : g.Prices F M p d)
    (ht : T ⊆ F) (hu : U ∈ g.parts F)
    (ha : g.Authorized F p d S U (g.partEdges F T U)) (hc : g.joins C S)
    (hb : g.independent (F \ T ∪ C) B) :
    (∑ x ∈ B ∩ U, p x) + (∑ x ∈ S ∩ U, d x) ≤
      peak p U + (∑ _x ∈ g.visited (F \ T ∪ C) S B ∩ U, peak d S) + g.bill (g.partEdges F T U) := by
  rcases (S ∩ U).eq_empty_or_nonempty with he|hn
  · obtain ⟨a,ha'⟩ := g.nonempty_part hu
    have h1 : (B ∩ U).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      obtain ⟨h3,h4⟩ := mem_inter.mp hy
      exact hb x h1 y h3 (g.owned_piece hf.forest ht hu h2 h4 ha' (by simp [ha.1 he,Split.Same]))
    rw [he,sum_empty,add_zero]
    exact ((peak_one p inter_subset_right h1).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ => peak_nn _ _))).trans
        (le_add_of_nonneg_right (g.bill_nn _))
  · obtain ⟨a,ha',hcut⟩ := ha.2 hn
    have hout := g.outside hf.forest ht hu hb ha' S
    have hle := hcut _ (sdiff_subset.trans inter_subset_right) hout
    have h1 := (card_le_card (inter_subset_left (s₂:=U))).trans (g.touched_once hc hb)
    have h2 := one_premium (S:=S) (fun v hv => ((h U hu).under v hv).2) inter_subset_right h1
      (inter_subset_right (s₁:=S)) inter_subset_left
    have h3 : g.visited (F \ T ∪ C) S B ∩ U ⊆ B ∩ U :=
      inter_subset_inter (filter_subset _ _) (Subset.refl _)
    rw [sum_sdiff_eq_sub h3] at hle
    linarith only [hle,h2]

theorem merge_rent (hf : g.Stable F p) (h : g.Prices F M p d) (ht : T ⊆ F)
    (ha : ∀ U ∈ g.parts F, g.Authorized F p d S U (g.partEdges F T U)) (hc : g.joins C S) :
    g.rent (F \ T ∪ C) p + (∑ v ∈ S, d v) ≤ g.rent F p + peak d S + g.bill T := by
  obtain ⟨B,hb,he⟩ := g.rent_selected (F \ T ∪ C) hf.nn
  have hsum := sum_le_sum (fun U hu => g.charge_part hf h ht hu (ha _ hu) hc hb)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,g.sum_parts,g.sum_parts,
    g.sum_parts,g.owned_bill] at hsum
  have hle : (∑ _x ∈ g.visited (F \ T ∪ C) S B, peak d S) ≤ peak d S := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_of_le_one_left (peak_nn _ _) (by exact_mod_cast g.touched_once hc hb)
  rw [he]
  exact hsum.trans (add_le_add (add_le_add le_rfl hle) le_rfl)

end
end R67.Net
