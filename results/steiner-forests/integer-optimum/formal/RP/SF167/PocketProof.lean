import RP.SF167.BackInside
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



theorem local_one (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hf : a.frames J I H) (ht : a.pertains c J r U)
    (hi : word g U ∈ I) (he₁ : e₁ ∈ a.labelEdges J U) (hne : e₁ ∉ a.inner J I) :
    ∃ v ∈ U, radius*g.publicTime P h (word g U) ≤ a.purse J I H v := by
  by_contra! hsmall
  obtain ⟨x,hx,hx'⟩ := a.inner_pin hu hr ht.1
  obtain ⟨e,he,hx₁,he',hc⟩ := a.pocket hr hu hf ht hi hx hx' he₁ hne hsmall
  let i := word g U
  have heF := (mem_filter.mp he').1
  have htU : e ∈ g.crossingSet F (Net.tag U) :=
    mem_filter.mpr ⟨heF,(mem_filter.mp he).2⟩
  have hx₀ : (prepaid g P).within x x ((radius+2*Sweep.reach)*g.publicTime P h i) :=
    ((prepaid g P).within_self _).mono (mul_nonneg
      (add_nonneg radius_pos.le (by positivity)) (g.public_nn ..))
  have row (d) (hd : g.target P F d=J) (hd' : a.paths e d ≠ 0) :
      word g (a.sector J I U x) d ≠ 0 :=
    (a.recorded_side heF hd (a.closed_sector hr hu x J I)
      (fun f h₁ h₂ => (hc x hx hx₀ f h₁ h₂).1)).mpr ⟨he',hd'⟩
  have hno : ¬a.visiting J U := by
    intro hv
    have hwidth : g.width F (Net.tag U) = 2 := by
      have hsub : {e,e₁} ⊆ g.crossingSet F (Net.tag U) :=
        insert_subset htU (singleton_subset_iff.mpr (a.label_sub _ _ he₁))
      have hd : e ≠ e₁ := fun h => hne (h ▸ hx₁)
      exact le_antisymm ht.2.2.1 (by simpa [Net.width,hd] using card_le_card hsub)
    obtain ⟨_,d,hd,hd'⟩ := mem_filter.mp (a.through_both hr hu ht.2.2.2.1 hwidth hv htU)
    exact row d (a.fixed J d hd) hd' (a.unmarked (J:=J) (fun ⟨v,hv,hu'⟩ =>
      ht.2.2.2.1 ⟨v,hv,(mem_inter.mp hu').1⟩) hd)
  have hsingle : a.single = true := by
    by_contra hh
    have hv : ¬a.fold J U := fun h => hno (h.2.resolve_left hh)
    rw [labelEdges,ite_eq_right hv] at he₁
    exact hne ((card_le_one.mp (a.one_on_road hr hu ht.1 ht.2.2.1).le _ he _ he₁) ▸ hx₁)
  obtain ⟨_,d,hd,hd'⟩ := mem_filter.mp (ht.2.2.2.2 htU)
  have hdJ := a.words_inside hd
  obtain ⟨v,hv,y,hy,hn,hz,hz'⟩ := a.teammate hr hu ht hsingle hd (row d hdJ hd')
  obtain ⟨hv,hv'⟩ := mem_inter.mp hv
  have hs := a.limited hr hu hf ht he₁ hne
  have hm := a.short_walk hf hs hx hv (g.walk_symm (g.in_block.mp hv')) hsmall
  have hxy := (hm.trans hz).mono (le_of_eq (add_mul ..).symm)
  have ht' := (a.recorded_side heF hdJ (a.closed_sector hr hu y J I)
    (fun f h₁ h₂ => (hc y hy hxy f h₁ h₂).1)).mp hz'
  exact hn (hc y hy hxy e (a.roads ht.1 (mem_filter.mp he).1)
    (mem_filter.mp ht'.1).2).2

end Docket
end Era
end
end R67
