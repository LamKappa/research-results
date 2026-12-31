import RP.SF167.EligibleOffer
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

omit [DecidableEq D] in
theorem alone_here (ho : owners g P F i={J}) (hd : i d ≠ 0) : g.target P F d=J := by
  have hx : g.target P F d ∈ owners g P F i := owner_iff.mpr ⟨_,hd,rfl⟩
  rwa [ho,mem_singleton] at hx

def collides (i j : Mask D) := ∃ k : Width,j (a.packet i k) ≠ 0
def missing (J : Finset V) (I : Finset (Mask D)) (U : Finset V) :=
  p*(g.width (tree g P F J \ a.goods J I) (Net.tag U) : ℚ)
theorem missing_nn (a : Docket g P F h Y T) (J : Finset V) (I : Finset (Mask D)) (U : Finset V) :
    0 ≤ a.missing J I U := mul_nonneg p_pos.le (Nat.cast_nonneg _)

theorem left_over (a : Docket g P F h Y T) (J : Finset V) (I : Finset (Mask D)) :
    sumOver g T (fun _ U => a.missing J I U)+p*g.bill (a.goods J I) ≤ p*g.bill (tree g P F J) := by
  have ht := residual_price a.clock a.history (tree g P F J \ a.goods J I)
  have hh : g.bill (tree g P F J \ a.goods J I)+g.bill (a.goods J I) = g.bill (tree g P F J) :=
    sum_sdiff fun _ hi => a.includes hi
  simp only [missing,sumOver,mul_assoc,←mul_sum] at ht ⊢
  rw [←mul_add,←hh]
  exact mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) p_pos.le
theorem full_double (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hx : ¬a.edgeCase J U) (hw : g.width F (Net.tag U)≤2) (hv : a.visiting J U) :
    a.holdsAll J I U := by
  have h1 := a.no_end_inner (a.locked hr hu) (Subset.refl _) hx
  have h₀ := Net.width_mono (g:=g) (show a.trunk J ⊆ F from support_sub ..) (Net.tag U)
  have h₂ : g.width F (Net.tag U)=2 := by unfold visiting at hv;omega
  exact (a.through_both hr hu hx h₂ hv).trans (a.trunk_sub J I)

include a
omit [DecidableEq D] in
theorem primary_share (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J}) (hw : g.width F (Net.tag U)≤2) :
    g.crossingSet F (Net.tag U) ⊆ tree g P F J := by
  have h (e : E) (he : e ∈ g.crossingSet F (Net.tag U)) :
      g.owner P F e=J := by
    by_contra hh
    have hbe : J ∈ owners g P F (word g U) := by rw [ho]; simp
    obtain ⟨d,hd,hd'⟩ := owner_iff.mp hbe
    obtain ⟨i,hi,h₁⟩ := a.touches hr hu hd
    have own := (g.owned a.minimal a.routing (mem_filter.mp hi).1 h₁).symm.trans hd'
    have hne : e ≠ i := by intro h;apply hh;exact h ▸ own
    have h₂ : g.width F (Net.tag U)=2 := by
      have hx : {e,i} ⊆ g.crossingSet F (Net.tag U) :=
        insert_subset he (singleton_subset_iff.mpr hi)
      exact le_antisymm hw (by simpa only [Net.width,card_pair hne] using card_le_card hx)
    have h₃ := g.min_used a.minimal a.routing (mem_filter.mp he).1
    apply h₃
    funext x
    by_contra hn
    have hx := g.owned a.minimal a.routing (mem_filter.mp he).1 hn
    have hm : a.paths i x =0 := by
      by_contra ht
      exact hh (hx.symm.trans ((g.owned a.minimal a.routing (mem_filter.mp hi).1 ht).trans own))
    have hg : word g U x≠0 := by
      rw [word,pair_eq a.routing (a.locked hr hu) h₂ he hi hne x,hm,add_zero]
      exact hn
    exact hh (hx.symm.trans (alone_here ho hg))
  exact fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,h _ he⟩

omit [DecidableEq D] in
theorem tree_one (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hj : J ∈ owners g P F (word g U))
    (ht : g.width F (Net.tag U)=(owners g P F (word g U)).card) :
    g.width (tree g P F J) (Net.tag U)=1 := by
  let Z := g.crossingSet F (Net.tag U)
  let f := g.owner P F
  have hs : owners g P F (word g U) ⊆ Z.image f := by
    intro B hb
    obtain ⟨d,hd,rfl⟩ := owner_iff.mp hb
    obtain ⟨e,he,hx⟩ := Net.touched_by a.minimal (a.locked hr hu) hd
    exact mem_image.mpr ⟨e,he,hx.symm⟩
  have hi : Set.InjOn f Z := card_image_iff.mp
    (le_antisymm card_image_le (ht.trans_le (card_le_card hs)))
  obtain ⟨e,he,hJ⟩ := mem_image.mp (hs hj)
  rw [← Net.onlyOne_iff]
  refine ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,hJ⟩,(mem_filter.mp he).2,?_⟩
  intro z hz hn
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  by_contra hh
  exact hn (hi (mem_filter.mpr ⟨hz,hh⟩) he (hz'.trans hJ.symm))

theorem used_or_missing (he : e ∈ g.crossingSet (tree g P F J) (Net.tag U))
    (hn : e ∉ a.goods J I) : p ≤ a.missing J I U := by
  obtain ⟨h₀,h₁⟩ := mem_filter.mp he
  have ht : 0 < g.width (tree g P F J \ a.goods J I) (Net.tag U) :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨h₀,hn⟩,h₁⟩⟩
  exact le_mul_of_one_le_right p_pos.le (Nat.one_le_cast.mpr ht)

omit [DecidableEq D] in
theorem pay_named (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ht : g.width (tree g P F J) (Net.tag U)=1)
    (he : e ∈ g.crossingSet (tree g P F J) (Net.tag U))
    (hx : a.paths e d ≠ 0) : word g U d ≠ 0 := by
  have he' := (mem_filter.mp he).1
  rw [word,a.routing _ (a.locked hr hu),sum_eq_single_of_mem e (tree_sub he')]
  · rw [(bit_cases _).resolve_left (mem_filter.mp he).2,one_mul]
    exact hx
  intro j hj hne
  by_cases h1 : a.paths j d=0
  · rw [h1,mul_zero]
  have h2 : g.owner P F j=J :=
    (g.owned a.minimal a.routing hj h1).symm.trans
      ((g.owned a.minimal a.routing (tree_sub he') hx).trans (mem_filter.mp he').2)
  have hz : g.jump (Net.tag U) j=0 := by
    by_contra h
    exact hne (card_le_one.mp ht.le _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hj,h2⟩,h⟩) _ he)
  rw [hz,zero_mul]

theorem through_user (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ht : g.width (tree g P F J) (Net.tag U)=1)
    (hn : ∀ d ∈ a.roots J,word g U d=0) (h₀ : a.missing J I U < p) :
    ∃ i ∈ I,a.collides i (word g U) := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < g.width (tree g P F J) (Net.tag U) by omega)
  have hx : e ∈ a.goods J I := Classical.byContradiction fun h => h₀.not_ge (a.used_or_missing he h)
  obtain ⟨_,d,hd,hd'⟩ := mem_filter.mp hx
  have hb := a.pay_named hr hu ht he hd'
  obtain ⟨i,hi,z,rfl⟩ := Pouch.enters.mp ((mem_union.mp hd).resolve_left
    (fun h => hb (hn _ h)))
  exact ⟨i,(mem_inter.mp hi).1,z,hb⟩
end Docket
end Era
end
end R67
