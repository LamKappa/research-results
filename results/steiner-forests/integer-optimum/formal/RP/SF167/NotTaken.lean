import RP.SF167.ExposurePay
namespace R67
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


theorem two_or_none (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J}) (hw : g.width F (Net.tag U)=2)
    (hd : ∀ d ∈ a.wordsAt J I,word g U d=0) (hmiss : ¬ a.holdsAll J I U) :
    2*p ≤ a.missing J I U := by
  obtain ⟨e,he,ha⟩ := not_subset.mp hmiss
  have hs : g.crossingSet F (Net.tag U) ⊆
      g.crossingSet (tree g P F J \ a.goods J I) (Net.tag U) := by
    intro f hf
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨a.primary_share hr hu ho hw.le hf,?_⟩,(mem_filter.mp hf).2⟩
    intro h
    have hn : e≠f := fun he => ha (he.symm ▸ h)
    obtain ⟨_,d,hd',hf'⟩ := mem_filter.mp h
    have hx : a.paths e d = 0 := by
      by_contra hn
      exact ha (mem_filter.mpr ⟨(mem_filter.mp he).1,d,hd',hn⟩)
    have hv := hd _ hd'
    rw [word,pair_eq a.routing (a.locked hr hu) hw he hf hn d,hx,zero_add] at hv
    exact hf' hv
  rw [missing,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ p_pos.le
  unfold Net.width
  exact_mod_cast hw.symm.trans_le (card_le_card hs)

theorem covered_sources (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J}) (hw : g.width F (Net.tag U)≤2)
    (hi : word g U ∈ a.entries J) (hn : word g U ∉ I)
    (he : ¬a.edgeCase J U) :
    a.slope J U ≤ a.missing J I U+a.claimCost I J r U := by
  by_cases hall : a.holdsAll J I U
  · have ht : a.pertains I J r U := ⟨hi,hn,hw,he,hall⟩
    rw [claimCost,ite_eq_left ht]
    exact le_add_of_nonneg_left (a.missing_nn ..)
  apply le_add_of_le_of_nonneg _ (a.claim_bound hr hu I J).1
  apply (a.slope_good J U).2.trans
  split
  next ht =>
    have hp := ht.2.resolve_right (fun h => hall (a.full_double hr hu he hw h))
    refine a.two_or_none hr hu ho ht.1 ?_ hall
    intro d hd
    rcases mem_union.mp hd with h|h
    · exact a.unmarked he h
    obtain ⟨j,hj,k,rfl⟩ := Pouch.enters.mp h
    obtain ⟨hj,hm⟩ := mem_inter.mp hj
    by_contra h
    have ht := Net.exclusive a.history (a.publicRow _ hi) (a.publicRow _ hm)
      ((Pricing.preferred a.history (a.publicRow _ hi)).mp (a.priority hp _ _ hi))
      ((Pricing.preferred a.history (a.publicRow _ hm)).mp (a.priority hp _ _ hm)) h
      (a.mark _ _ hm k)
    exact hn (ht.symm ▸ hj)
  obtain ⟨e,he,h₁⟩ := not_subset.mp hall
  exact a.used_or_missing (mem_filter.mpr ⟨a.primary_share hr hu ho hw he,(mem_filter.mp he).2⟩) h₁

end Docket
end Era
end
end R67
