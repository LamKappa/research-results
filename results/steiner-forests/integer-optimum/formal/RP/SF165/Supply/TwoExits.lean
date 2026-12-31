import RP.SF165.Supply.Sector

/-! A missing non-full edge has to be paid by an endpoint purse.
In the exceptional two-used-edge case use a path containing the other
edge. This proof includes the one-name C16 replacement branch. -/
namespace R65.Supply.Transport
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize prec prec_pos prec_eq ε p p_pos
open R67.Era (word sumOver sums nonnegative_sum)
open R67.Net (tag)
open scoped Classical
variable {V E D E₀ D₀ : Type} [DecidableEq V] [Fintype V]
    [DecidableEq E] [DecidableEq E₀] [DecidableEq D] [Fintype D₀]
    {o : Net V E₀ D₀} {T : Finset (Era V E₀)}
    {g : Net V E D} {F H : Finset E} {y : Mask D₀ → ℚ}
    {i j : Mask D₀} {I I' c : Finset (Mask D₀)}
    {U S : Finset V} {x v z : V} {e e₁ e₂ : E} {d : D} {r : Era V E₀}


namespace Frame
variable (a : Frame o T g F y)


theorem local_one (hf : a.frames I H) (ht : a.Pertains c U)
    (hi : word o U ∈ I) (he₁ : e₁ ∈ a.labelEdges c U) (hne : e₁ ∉ a.inner I) :
    ∃ v ∈ U, radius*y (word o U) ≤ a.purse I H v := by
  by_contra! hsmall
  obtain ⟨x,hx,hx'⟩ := inside (ht.separates center)
  obtain ⟨e,he,he₀,he',hc⟩ := a.pocket hf ht hi hx hx' he₁ hne hsmall
  let i := word o U
  have hE : e ∈ g.crossingSet F (tag U) :=
    mem_filter.mpr ⟨(mem_filter.mp he').1,(mem_filter.mp he).2⟩
  have hf₁ := a.label_sub ht he₁
  have hn : e≠e₁ := fun h => hne (h ▸ he₀)
  have high : Cfg.phys < a.residual c U := by
    by_contra h
    rw [labelEdges,ite_eq_right h] at he₁
    exact hn (card_le_one.mp (a.road_once ht).le _ he _ he₁)
  have mem (d) (hp : Trace g F d (a.route d)) (hm : e ∈ a.route d) :
      word g (a.sector I U x) d ≠ 0 :=
    (hp.single (fun f hv => (hc x hx (a.local_self x i) _ hv).1)).mpr ⟨he',hm⟩
  rcases ht.double high with hb|near
  · obtain ⟨d,hd,f,hf',hp⟩ := hb
    have hd' := a.primary d hd
    have heR : e ∈ a.route d := by
      by_cases hf : f=e
      · exact hf ▸ hp
      exact hd'.even_other ht.narrow (a.unmarked (Subset.refl _) ht.clear hd) hf' hE hf hp
    exact mem d hd' heR (a.unmarked inter_subset_left ht.clear hd)
  obtain ⟨d,hd,hf'⟩ := mem_biUnion.mp (a.cash_cross ht he₁)
  have hd' := a.selected hd
  by_cases hop : word g U d ≠ 0
  · obtain ⟨z,hz,hs⟩ := inside hop
    have hxz := ((near d hd).2 hop x hx' z hz hs).mono
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left radius_pos.le) (a.nn _))
    have hz' := stays hop hs (show a.sector I U z ⊆ U from inter_subset_left) (a.inside_sector hz I)
    obtain ⟨_,hroute⟩ := (hd'.single
      (fun f hv => (hc z hz hxz f hv).1)).mp hz'
    exact hd'.odd_other ht.narrow hop hE hf₁ hn hroute hf'
  have hzero := not_not.mp hop
  have hroute := hd'.even_other ht.narrow hzero hf₁ hE hn.symm hf'
  have hinside := mem d hd' hroute
  have hlim := a.limited hf ht he₁ hne
  have away (v z : V) (hv : v ∈ a.sector I U x) (hz : z ∈ U)
      (hn : z ∉ a.sector I U x)
      (hclose : g.within v z ((2*Grades.reach)*y i))
      (hx₁ : v ∉ a.sector I U z → word g (a.sector I U z) d ≠ 0) : False := by
    obtain ⟨hu,hw⟩ := mem_inter.mp hv
    have hnear := a.short_walk hf hlim hx hu (g.walk_symm (g.in_block.mp hw)) hsmall
    have hxz := (hnear.trans hclose).mono (le_of_eq (add_mul ..).symm)
    have hfound := hx₁ fun h => hn (a.sectors hv h hz)
    obtain ⟨f,hf,_⟩ := hd'.cross hfound
    exact hn (hc z hz hxz f hf).2
  rcases R67.Era.Docket.jump_between
      (show a.sector I U x ⊆ U from inter_subset_left) hinside hzero with
    ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩
  · apply away _ _ h₁ h₂ h₃ ((near d hd).1 (mem_inter.mp h₁).1 h₂)
    intro hno h
    exact hno ((R67.Net.tagged.mp (sub_eq_zero.mp h)).mpr (a.inside_sector h₂ I))
  apply away _ _ h₁ h₂ h₃ ((near d hd).1 h₂ (mem_inter.mp h₁).1).symm
  intro hno h
  exact hno ((R67.Net.tagged.mp (sub_eq_zero.mp h)).mp (a.inside_sector h₂ I))

end Frame
end
end R65.Supply.Transport
