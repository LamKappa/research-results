import RP.SF167.RepeatedCut
import RP.SF167.MarkedRate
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


theorem private_name (hi : owners g P F i = {J}) (hd : i d ≠ 0) : g.target P F d = J :=
  mem_singleton.mp (hi ▸ (owner_iff.mpr ⟨d,hd,rfl⟩ : g.target P F d ∈ owners g P F i))

theorem the_only (hn : i ≠ 0) (h₁ : ∀ d,i d ≠ 0 → g.target P F d = J) :
    owners g P F i = {J} := by
  apply Subset.antisymm
  · intro B hb
    obtain ⟨d,hd,rfl⟩ := owner_iff.mp hb
    exact mem_singleton.mpr (h₁ _ hd)
  rw [singleton_subset_iff,owner_iff]
  have he : ∃ d, i d ≠ 0 := by by_contra! hh;exact hn (funext hh)
  obtain ⟨d,hd⟩ := he
  exact ⟨d,hd,h₁ _ hd⟩

include hc hf hs in
omit [Fintype D] in
theorem true_projection (hb : b ∈ allMixed g P F T)
    (he : e ∈ g.crossingSet F (Net.tag b.2)) :
    g.isolate P F (g.owner P F e) (word g b.2) = s e := by
  obtain ⟨ht,hu⟩ := at_book.mp (mem_filter.mp hb).1
  exact Net.exact_crossing (Z:=recordOf) (r:=b) hf hs (frozen hc ht hu) (mem_filter.mp hb).2.2 he

include hc hf in
theorem crossing_owners (hb : b ∈ allMixed g P F T) :
    (g.crossingSet F (Net.tag b.2)).image (g.owner P F) =
      owners g P F (word g b.2) := by
  obtain ⟨p,hp⟩ := g.routes_of_completion hf.serves
  obtain ⟨ht,hu⟩ := at_book.mp (mem_filter.mp hb).1
  ext J
  constructor
  · intro hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [←ownership_eq,true_projection hc hf hp hb he]
    exact g.min_used hf hp (mem_filter.mp he).1
  intro hj
  obtain ⟨d,hd,rfl⟩ := owner_iff.mp hj
  obtain ⟨e,he,h'⟩ := Net.touched_by hf (frozen hc ht hu) hd
  exact mem_image.mpr ⟨_,he,h'.symm⟩

include hc hf in
theorem count_owners (hb : b ∈ allMixed g P F T) :
    (owners g P F (word g b.2)).card = g.width F (Net.tag b.2) := by
  rw [←crossing_owners hc hf hb]
  exact card_image_of_injOn (mem_filter.mp hb).2.2

include hc hf in
theorem pair_size (hb : b ∈ allPairs g P F T j) :
    (owners g P F j).card = 2 := by
  obtain ⟨hm,he⟩ := pair_to_mixed hb
  obtain ⟨_,a,c,h'⟩ := mem_filter.mp (mem_filter.mp hb).1
  rw [←he]
  exact (count_owners hc hf hm).trans h'.full.1

include hc hh hf in
theorem follows (hb : b ∈ allPairs g P F T j)
    (hp : Pricing.priority g P h j = true) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J}) (hd : word g U d ≠ 0) (hj : j d ≠ 0) :
    ∃ q ∈ T,r.old ⊆ q.old ∧ TwiceAt g q j := by
  have hm : j ∈ g.labels P h :=
    (pair_to_mixed hb).2 ▸ listed hc (mem_filter.mp (pair_to_mixed hb).1).1
  obtain ⟨q,hq,h₂⟩ := priority_repeats hc hh hm hp
  refine ⟨q,hq,?_,h₂⟩
  rcases le_total r.finish q.finish with ht|ht
  · exact (hc.nested hr hq ht).1
  have h₁ := before_pure (hc.nested hq hr ht).1 h₂ hj hu hd
  have hs : owners g P F j ⊆ owners g P F (word g U) := by
    intro B hB
    obtain ⟨d,hd,rfl⟩ := owner_iff.mp hB
    exact owner_iff.mpr ⟨_,h₁ _ hd,rfl⟩
  have ha := card_le_card hs
  rw [ho,pair_size hc hf hb,card_singleton] at ha
  contradiction

end
end R67.Era
