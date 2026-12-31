import RP.SF167.GroupLedger
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief



omit [Fintype E] [DecidableEq D] tune in
theorem owner_mix (hm : mixed g P F i) : g.multiOwner P F i := by
  obtain ⟨J,hJ,K,hK,h⟩ := one_lt_card.mp hm
  obtain ⟨d,hd,rfl⟩ := owner_iff.mp hJ
  obtain ⟨z,hz,rfl⟩ := owner_iff.mp hK
  exact ⟨_,_,hd,hz,h⟩

variable (a : Scene g P F h Y T) (hb : b ∈ book g T)
include a hb
omit [Fintype E] [DecidableEq D] in
theorem owners_seen :
    owners g P F (letter g b) ⊆ (crossings g F b).image (g.owner P F) := by
  intro J hJ
  obtain ⟨d,hd,rfl⟩ := owner_iff.mp hJ
  obtain ⟨ht,hu⟩ := at_book.mp hb
  obtain ⟨e,he,hy⟩ := Net.touched_by a.minimal (frozen a.clock ht hu) hd
  exact mem_image.mpr ⟨_,he,hy.symm⟩

omit [Fintype E] [DecidableEq D] in
theorem size_of_owners : nc g P F b ≤ weight g F b :=
  (card_le_card (owners_seen a hb)).trans card_image_le

omit [Fintype E] [DecidableEq D] in
theorem separate_at (hm : mixed g P F (letter g b)) :
    b ∈ allMixed g P F T ↔ nc g P F b=weight g F b := by
  refine ⟨fun h => count_owners a.clock a.minimal h, fun h => ?_⟩
  refine mem_filter.mpr ⟨hb,le_trans (show 2 ≤ nc g P F b from hm) h.le,?_⟩
  apply card_image_iff.mp
  exact le_antisymm card_image_le (h.symm.trans_le (card_le_card (owners_seen a hb)))

omit [Fintype E] [DecidableEq D] in
theorem pair_at (hm : mixed g P F (letter g b)) :
    b ∈ allPairs g P F T (letter g b) ↔ weight g F b=2 := by
  constructor
  · intro ht
    obtain ⟨_,i,j,hj⟩ := mem_filter.mp (mem_filter.mp ht).1
    exact hj.full.1
  intro hw
  obtain ⟨ht,hu⟩ := at_book.mp hb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,Net.mixed_pair a.minimal
    (frozen a.clock ht hu) (owner_mix hm) hw⟩,rfl⟩

omit [Fintype E] [DecidableEq D] a tune in
theorem owner_here (hJ : J ∈ owners g P F (letter g b)) : 2 ≤ count g P F b.1 J :=
  occupied_two (card_pos.mpr ⟨b.2,mem_filter.mpr ⟨(at_book.mp hb).2,hJ⟩⟩)

omit [Fintype E] [DecidableEq D] in
theorem owner_timely (hl : low g P F b.1 J) : timely g P F T a.cap J (letter g b) := by
  obtain ⟨ht,hu⟩ := at_book.mp hb
  exact ⟨_,ht,_,hu,rfl,hl.le.trans (two_le.trans (a.low _))⟩

omit [Fintype E] [DecidableEq D] in
theorem many_owners (hm : mixed g P F (letter g b)) (hJ : J ∈ owners g P F (letter g b))
    (he : nc g P F b=weight g F b) : weight g (tree g P F J) b=1 := by
  obtain ⟨e,he',heJ⟩ := mem_image.mp (owners_seen a hb hJ)
  obtain ⟨hef,heh⟩ := mem_filter.mp he'
  have hin := (mem_filter.mp ((separate_at a hb hm).mpr he)).2.2
  apply card_eq_one.mpr
  refine ⟨e,?_⟩
  ext x
  simp only [Net.crossingSet,tree,mem_filter,mem_singleton]
  refine ⟨fun h => hin (mem_filter.mpr ⟨h.1.1,h.2⟩) he' (h.1.2.trans heJ.symm),?_⟩
  rintro rfl
  exact ⟨⟨hef,heJ⟩,heh⟩

end Brief
end
end R67.Era.Season.Scene
