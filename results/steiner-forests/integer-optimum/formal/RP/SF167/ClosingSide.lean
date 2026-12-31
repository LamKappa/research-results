import RP.SF167.SharedLabels
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

variable {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)


def LastSeat (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) : Prop :=
  ∃ r ∈ T, ∃ U ∈ g.active r.old, owners g P F (word g U)={J} ∧
    count g P F r J=2 ∧ word g U=finalMask g P F T J

def PairedSeat (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (i : Mask D) : Prop :=
  ∃ r ∈ T, ∃ U ∈ g.active r.old, ∃ W ∈ g.active r.old,
    owners g P F (word g U)={J} ∧ owners g P F (word g W)={J} ∧
    word g U=i ∧ word g U+word g W=finalMask g P F T J

theorem last_private (hp : LastSeat g P F T J) :
    owners g P F (finalMask g P F T J) = {J} := by
  obtain ⟨_,_,_,_,ho,_,he⟩ := hp
  rwa [←he]

theorem last_named (hp : LastSeat g P F T J) : ∃ d, finalMask g P F T J d ≠ 0 := by
  obtain ⟨d,hd,_⟩ := owner_iff.mp ((last_private hp).symm ▸ (mem_singleton_self J) :
    J ∈ owners g P F (finalMask g P F T J))
  exact ⟨d,hd⟩

include hc in
theorem last_posted (hp : LastSeat g P F T J) :
    finalMask g P F T J ∈ g.labels P h := by
  obtain ⟨_,hr,_,hu,_,_,he⟩ := hp
  rw [←he]
  exact appears_public hc hr hu

theorem pair_private (hp : PairedSeat g P F T J i) : owners g P F i = {J} := by
  obtain ⟨_,_,_,_,_,_,ho,_,rfl,_⟩ := hp
  exact ho

include hc in
theorem pair_posted (hp : PairedSeat g P F T J i) : i ∈ g.labels P h := by
  obtain ⟨_,hr,_,hu,_,_,_,_,rfl,_⟩ := hp
  exact appears_public hc hr hu

include hc hh hf hs in
theorem same_last (hp : LastSeat g P F T J) (hb : b ∈ allPairs g P F T j)
    (hj : Pricing.priority g P h j = true) (hd : finalMask g P F T J d ≠ 0) (hd' : j d ≠ 0) :
    ∃ e ∈ g.crossingSet F (Net.tag b.2), s e = finalMask g P F T J := by
  obtain ⟨r,hr,U,hu,ho,h₂,he⟩ := hp
  obtain ⟨q,hq,hrq,ht⟩ := follows hc hh hf hb hj hr hu ho (he.symm ▸ hd) hd'
  have hn : J ∈ owners g P F j := owner_iff.mpr ⟨_,hd',(last_iff.mp hd).1⟩
  obtain ⟨W,hw⟩ := card_pos.mp (show 0 < (showing g q j).card by
    unfold TwiceAt at ht
    rw [ht]
    decide)
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  have hv : J ∈ owners g P F (word g W) := hw'.symm ▸ hn
  have h₂' := le_antisymm ((count_mono hrq).trans_eq h₂)
    (occupied_two (post_owner hc hq hw hv).1)
  have hm := two_rows hc hq hw hv h₂'
  rw [hw'] at hm
  obtain ⟨hm',hw''⟩ := pair_to_mixed hb
  change word g b.2=j at hw''
  have hw₀ : J ∈ (g.crossingSet F (Net.tag b.2)).image (g.owner P F) :=
    by rw [crossing_owners hc hf hm',hw''];exact hn
  obtain ⟨e,he,hJ⟩ := mem_image.mp hw₀
  refine ⟨e,he,?_⟩
  rw [← true_projection hc hf hs hm' he,hJ,hw'']
  exact hm

end
end R67.Era
