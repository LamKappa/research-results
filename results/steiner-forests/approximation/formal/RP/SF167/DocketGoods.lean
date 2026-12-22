import RP.SF167.Dockets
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

omit [Fintype D] [Fintype V] [DecidableEq V] in
omit [DecidableEq D] in
theorem pair_eq {i j : E} {rowsF : E → Mask D} {c : V → Bit} (hr : g.Routing P F rowsF)
    (hp : g.closed P c) (hw : g.width F c=2) (hi : i ∈ g.crossingSet F c)
    (hj : j ∈ g.crossingSet F c) (hn : i ≠ j) (d : D) :
    g.sig c d = rowsF i d + rowsF j d := by
  have sub : {i,j} ⊆ g.crossingSet F c :=
    insert_subset hi (singleton_subset_iff.mpr hj)
  have he : ({i,j} : Finset E)=g.crossingSet F c :=
    eq_of_subset_of_card_le sub (by change g.width F c ≤ _; simp [hw,hn])
  have ht : ({i,j} : Finset E) ⊆ F :=
    sub.trans (filter_subset ..)
  rw [hr _ hp,← sum_subset ht]
  · rw [sum_pair hn,(bit_cases _).resolve_left (mem_filter.mp hi).2,
      (bit_cases _).resolve_left (mem_filter.mp hj).2,one_mul,one_mul]
  intro k hk hne
  have h0 : g.jump c k = 0 := by
    by_contra hb
    exact hne (he.symm ▸ (show k ∈ g.crossingSet F c from mem_filter.mpr ⟨hk,hb⟩))
  rw [h0,zero_mul]



def representative (i : Mask D) := a.packet i center
def road (i : Mask D) := F.filter fun e => a.paths e (a.representative i)≠0
def trunk (J : Finset V) := support F a.paths (a.roots J)
def wordsAt (J : Finset V) (I : Finset (Mask D)) :=
  a.roots J ∪ Pouch.collected a.packet (I ∩ a.entries J)
def goods (J : Finset V) (I : Finset (Mask D)) :=
  support F a.paths (a.wordsAt J I)
def used (J : Finset V) (I : Finset (Mask D)) := P ∪ a.goods J I

theorem words_inside (hid : d ∈ a.wordsAt J I) : g.target P F d=J := by
  rcases mem_union.mp hid with h|h
  · exact a.fixed _ _ h
  obtain ⟨i,hi,k,rfl⟩ := Pouch.enters.mp h
  exact a.owner _ _ (mem_inter.mp hi).2 _ (a.mark _ _ (mem_inter.mp hi).2 _)

theorem includes (he : e ∈ a.goods J I) : e ∈ tree g P F J := by
  obtain ⟨he,d,hd,ho⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,(g.owned a.minimal a.routing he ho).symm.trans (a.words_inside hd)⟩

theorem trunk_sub (J : Finset V) (I : Finset (Mask D)) : a.trunk J ⊆ a.goods J I := by
  intro e he
  obtain ⟨he,d,hd,hx⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,d,mem_union_left _ hd,hx⟩

theorem grow {J : Finset V} (hI : I ⊆ I') : a.goods J I ⊆ a.goods J I' := by
  intro e he
  obtain ⟨he,d,hd,hn⟩ := mem_filter.mp he
  have hsub : a.wordsAt J I ⊆ a.wordsAt J I' :=
    union_subset_union (Subset.refl _) (Pouch.collected_mono (inter_subset_inter hI (Subset.refl _)))
  exact mem_filter.mpr ⟨he,d,hsub hd,hn⟩
omit [DecidableEq D] in
theorem roads (hi : i ∈ a.entries J) :
    a.road i ⊆ tree g P F J := by
  intro e he
  obtain ⟨he,hp⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he,(g.owned a.minimal a.routing he hp).symm.trans
    (a.owner J i hi _ (a.mark J i hi center))⟩

theorem on_list (hI : I ⊆ a.entries J) :
    (prepaid g P).onNames (a.roots J ∪ Pouch.collected a.packet I) (a.used J I) := by
  intro d hd
  rw [used,goods,wordsAt,inter_eq_left.mpr hI]
  exact connected a.routing hd

def visiting (J : Finset V) (U : Finset V) := 0 < g.width (a.trunk J) (Net.tag U)
def edgeCase (J U : Finset V) := ∃ x ∈ g.important (a.roots J), x ∈ U
def holdsAll (J : Finset V) (I : Finset (Mask D)) (U : Finset V) :=
  g.crossingSet F (Net.tag U) ⊆ a.goods J I

omit [DecidableEq D] in
theorem unmarked (hb : ¬a.edgeCase J U) (hd : d ∈ a.roots J) :
    word g U d=0 := by
  obtain ⟨h1,h2⟩ := g.important_ends hd
  simp [word,Net.sig,Net.tag,
    show (g.ask d).1 ∉ U from fun he => hb ⟨_,h1,he⟩,
    show (g.ask d).2 ∉ U from fun he => hb ⟨_,h2,he⟩]

include a
omit [DecidableEq D] in
theorem locked (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    g.closed P (Net.tag U) := frozen a.clock hr hu

omit [DecidableEq D] in
theorem touches (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hd : word g U d≠0) :
    ∃ i ∈ g.crossingSet F (Net.tag U), a.paths i d ≠0 := by
  by_contra! hn
  apply hd
  rw [word,a.routing _ (a.locked hr hu)]
  apply sum_eq_zero
  intro e he
  by_cases h : g.jump (Net.tag U) e=0
  · rw [h,zero_mul]
  rw [hn _ (mem_filter.mpr ⟨he,h⟩),mul_zero]

omit [DecidableEq D] in
theorem once_only (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hd : word g U d≠0) (hw : g.width F (Net.tag U)≤2)
    (hi : e₁ ∈ g.crossingSet F (Net.tag U)) (hj : e₂ ∈ g.crossingSet F (Net.tag U))
    (h₁ : a.paths e₁ d ≠0) (h₂ : a.paths e₂ d ≠0) : e₁=e₂ := by
  by_contra hn
  have he : 2 ≤ g.width F (Net.tag U) := by
    have hx : {e₁,e₂} ⊆ g.crossingSet F (Net.tag U) :=
      insert_subset hi (singleton_subset_iff.mpr hj)
    simpa only [Net.width,card_pair hn] using card_le_card hx
  apply hd
  rw [word,pair_eq a.routing (a.locked hr hu) (le_antisymm hw he) hi hj hn d,
    (bit_cases _).resolve_left h₁,(bit_cases _).resolve_left h₂]
  decide


end Docket
end Era
end
end R67
