import RP.SF85.ExposurePay
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

theorem full_double (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hx : ¬a.edgeCase J U) (hw : g.width F (Net.tag U)≤2) (hv : a.visiting J U) :
    a.holdsAll J I U := by
  have h1 := a.no_end_inner (a.locked hr hu) (Subset.refl _) hx
  have h₀ := Net.width_mono (g:=g) (show a.trunk J ⊆ F from support_sub ..) (Net.tag U)
  have h₂ : g.width F (Net.tag U)=2 := by unfold visiting at hv;omega
  exact (a.through_both hr hu hx h₂ hv).trans (a.trunk_sub J I)

variable {a} {w' s' : Mask D → ℚ}
  (hw : a.Covers w' s') (hr : r ∈ T) (hu : U ∈ g.active r.old)
include hw hr hu

theorem Covers.for_item (hi : word g U ∈ a.entries J) (he : ¬a.edgeCase J U)
    (hn : g.width F (Net.tag U) ≤ 2) (ho : owners g P F (word g U)={J}) :
    a.slope J U ≤ a.receipts w' r U := by
  apply sum_window hw hr hu (J:=J)
  intro I hI
  by_cases hx : word g U ∈ I
  · apply le_trans _ (own hw hr hu hx J)
    unfold slope
    split
    · exact le_rfl
    exact min_le_left ..
  by_cases hg : a.holdsAll J I U
  · have hc : a.claimCost I J r U = a.slope J U :=
      ite_eq_left (show a.pertains I J r U from ⟨hi,hx,hn,he,hg⟩)
    apply guarantees hw hr hu
    exact hc.symm.le.trans (le_add_of_nonneg_left (a.missing_nn ..))
  obtain ⟨e,h₀,h₁⟩ := not_subset.mp hg
  have h' := (mem_filter.mp h₀).2
  have hy := a.primary_share hr hu ho hn h₀
  have hp := a.used_or_missing (J:=J) (U:=U) (mem_filter.mpr ⟨hy,h'⟩) h₁
  have hv : ¬a.visiting J U := fun h => hg (a.full_double hr hu he hn h)
  apply guarantees hw hr hu
  refine le_trans ?_ (hp.trans (le_add_of_nonneg_right (a.claim_bound hr hu _ _).1))
  rw [slope,ite_eq_right (fun t => hv t.2)]
  exact min_le_right ..

theorem Covers.absent (ht : g.width (tree g P F J) (Net.tag U)=1)
    (hn : ∀ d ∈ a.roots J,word g U d=0) (hm : word g U ∉ a.entries J) :
    min p (w' (word g U)) ≤ a.receipts w' r U := by
  apply sum_window hw hr hu (J:=J)
  intro I hI
  rcases le_or_gt p (a.missing J I U) with h|h
  · exact guarantees hw hr hu I ((min_le_left ..).trans (h.trans
      (le_add_of_nonneg_right (a.claim_bound hr hu _ _).1)))
  obtain ⟨i,hi,hc⟩ := a.through_user hr hu ht hn h
  exact (min_le_right ..).trans
    (covered_of_use hw hr hu hi (fun e => hm (e ▸ hI hi)) hc J)

theorem Covers.quiet (ht : g.width (tree g P F J) (Net.tag U)=1)
    (hn : ∀ d ∈ a.roots J,word g U d=0)
    (hx : ∀ i ∈ a.entries J, ¬a.collides i (word g U)) :
    p ≤ a.receipts w' r U := by
  apply sum_window hw hr hu (J:=J)
  intro I hI
  apply guarantees hw hr hu
  apply le_add_of_le_of_nonneg _ (a.claim_bound hr hu _ _).1
  apply le_of_not_gt
  intro h
  obtain ⟨i,hi,hc⟩ := a.through_user hr hu ht hn h
  exact hx _ (hI hi) hc

theorem Covers.no_items (ht : a.entries J=∅)
    (h0 : ∀ e ∈ g.crossingSet (tree g P F J) (Net.tag U),e ∉ a.trunk J) :
    p*(g.width (tree g P F J) (Net.tag U):ℚ) ≤ a.receipts w' r U := by
  apply sum_window hw hr hu (J:=J)
  intro I hi
  apply guarantees hw hr hu
  apply le_add_of_le_of_nonneg _ (a.claim_bound hr hu _ _).1
  apply mul_le_mul_of_nonneg_left _ p_pos.le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro e he
  obtain ⟨h1,h2⟩ := mem_filter.mp he
  have h' : a.goods J I=a.trunk J := by
    simp [goods,wordsAt,Pouch.collected,ht,trunk]
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨h1,h'.symm ▸ h0 _ he⟩,h2⟩

theorem Covers.no_visit (ht : a.entries J=∅) (h₀ : ¬a.visiting J U)
    (ho : owners g P F (word g U)={J}) (hn : g.width F (Net.tag U)=2) :
    2*p ≤ a.receipts w' r U := by
  have he : g.width (tree g P F J) (Net.tag U)=2 := by
    apply le_antisymm ((Net.width_mono tree_sub _).trans hn.le)
    apply hn.ge.trans
    apply card_le_card
    intro e he
    exact mem_filter.mpr ⟨a.primary_share hr hu ho hn.le he,(mem_filter.mp he).2⟩
  have hs : ∀ e ∈ g.crossingSet (tree g P F J) (Net.tag U),e ∉ a.trunk J := by
    intro e he ht'
    exact h₀ (card_pos.mpr ⟨e,mem_filter.mpr ⟨ht',(mem_filter.mp he).2⟩⟩)
  simpa only [he,Nat.cast_ofNat,mul_comm p] using hw.no_items hr hu ht hs
end Docket
end Era
end
end R85
