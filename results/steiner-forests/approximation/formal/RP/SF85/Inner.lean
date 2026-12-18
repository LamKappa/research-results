import RP.SF85.Receipts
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

def admitsSide (i : Mask D) (x : V) :=
  x = (g.ask (a.representative i)).1 ∨ x = (g.ask (a.representative i)).2

omit [DecidableEq D] in
theorem inner_pin (hu : U ∈ g.active r.old) (_hr : r ∈ T) (hi : word g U ∈ a.entries J) :
    ∃ x ∈ U,a.admitsSide (word g U) x := by
  have hd := show word g U (a.representative (word g U)) ≠ 0 from a.mark J _ hi center
  have he := (on_row hu).mp hd
  unfold positions at he
  rcases mem_insert.mp he.2 with h|h
  · exact ⟨_,by exact (congrArg (fun A => (g.ask (a.representative (word g U))).1 ∈ A) h.symm).mp (g.block_self ..),Or.inl rfl⟩
  · exact ⟨_,by exact (congrArg (fun A => (g.ask (a.representative (word g U))).2 ∈ A) (mem_singleton.mp h).symm).mp (g.block_self ..),Or.inr rfl⟩

omit [DecidableEq D] in
theorem side_still (hi : word g U ∈ a.entries J)
    (hx : a.admitsSide (word g U) x) (hS : S ⊆ U) (hx' : x ∈ S) :
    word g S (a.representative (word g U)) ≠ 0 := by
  have hd := show word g U (a.representative (word g U)) ≠ 0 from a.mark J _ hi center
  unfold word Net.sig at *
  intro he
  have heq := Net.tagged.mp (sub_eq_zero.mp he)
  apply hd
  apply sub_eq_zero.mpr
  apply Net.tagged.mpr
  rcases hx with h|h
  · exact iff_of_true (hS (h ▸ hx')) (hS (heq.mp (h ▸ hx')))
  exact iff_of_true (hS (heq.mpr (h ▸ hx'))) (hS (h ▸ hx'))

omit [DecidableEq D] in
theorem also_crosses {S : Finset V} (hs : g.closed P (Net.tag S))
    (i : Mask D) (hd : word g S (a.representative i)≠0) :
    0 < g.width (a.road i) (Net.tag S) := by
  by_contra! hn
  have he : g.crossingSet (a.road i) (Net.tag S)=∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
  apply hd
  rw [word,a.routing _ hs]
  apply sum_eq_zero
  intro e he'
  by_cases hx : a.paths e (a.representative i)=0
  · rw [hx,mul_zero]
  have hj : g.jump (Net.tag S) e=0 := by
    by_contra hn
    have hv : e ∈ g.crossingSet (a.road i) (Net.tag S) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨he',hx⟩,hn⟩
    rw [he] at hv
    contradiction
  rw [hj,zero_mul]

omit [DecidableEq D] in
theorem no_end_inner {S : Finset V} (hs : g.closed P (Net.tag S))
    (hS : S ⊆ U) (hb : ¬a.edgeCase J U) :
    g.width (a.trunk J) (Net.tag S) ≠1 := by
  intro hw
  obtain ⟨e,he,hj,ho⟩ := Net.onlyOne_iff.mpr hw
  obtain ⟨he,d,hd,hx⟩ := mem_filter.mp he
  have ht : ¬a.edgeCase J S := by
    rintro ⟨x,h₁,h₂⟩
    exact hb ⟨x,h₁,hS h₂⟩
  have hi := a.unmarked ht hd
  rw [word,a.routing _ hs,sum_eq_single_of_mem e he] at hi
  · rw [(bit_cases _).resolve_left hj,one_mul] at hi
    exact hx hi
  · intro j h hne
    by_cases hm : a.paths j d=0
    · rw [hm,mul_zero]
    · rw [ho _ (mem_filter.mpr ⟨h,d,hd,hm⟩) hne,zero_mul]

omit [DecidableEq D] in
theorem through_both (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hb : ¬a.edgeCase J U) (hw : g.width F (Net.tag U)=2) (ht : a.visiting J U) :
    g.crossingSet F (Net.tag U) ⊆ a.trunk J := by
  have hx := a.no_end_inner (a.locked hr hu) (Subset.refl _) hb
  have h₂ : g.width F (Net.tag U) ≤ g.width (a.trunk J) (Net.tag U) :=
    by unfold visiting at ht;omega
  have hs : (g.crossingSet (a.trunk J) (Net.tag U)) ⊆ g.crossingSet F (Net.tag U) :=
    filter_subset_filter _ (support_sub ..)
  exact (eq_of_subset_of_card_le hs h₂).symm.subset.trans (filter_subset _ _)

theorem kept_inside (hr : r ∈ T) (hu : U ∈ g.active r.old) (ht : a.pertains c J r U)
    (hx : a.admitsSide (word g U) x) (hx' : x ∈ S) (hs : S ⊆ U)
    (hK : g.crossingSet (a.rootSpan J (word g U)) (Net.tag S) ⊆
      g.crossingSet G (Net.tag U)) : a.labelEdges J U ⊆ G := by
  have hp : g.closed P (Net.tag S) := by
    intro e he
    apply sub_eq_zero.mp
    by_contra h
    exact (mem_filter.mp (hK (mem_filter.mpr ⟨mem_union_left _ he,h⟩))).2
      (sub_eq_zero.mpr (a.locked hr hu e he))
  let i := word g U
  let R := a.road i
  have h₀ : g.crossingSet R (Net.tag S) ⊆ g.crossingSet R (Net.tag U) := by
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he,(mem_filter.mp (hK
      (mem_filter.mpr ⟨mem_union_right _ (mem_union_right _ he),hj⟩))).2⟩
  have h₁ : g.crossingSet R (Net.tag U) ⊆ G := by
    have h₂ := (a.one_on_road hr hu ht.1 ht.2.2.1).le.trans
      (a.also_crosses hp i (a.side_still ht.1 hx hs hx'))
    intro e he
    rw [←eq_of_subset_of_card_le h₀ h₂] at he
    obtain ⟨hh,hj⟩ := mem_filter.mp he
    exact (mem_filter.mp (hK
      (mem_filter.mpr ⟨mem_union_right _ (mem_union_right _ hh),hj⟩))).1
  rw [labelEdges]
  split
  next h =>
    let A := a.trunk J
    have h3 : g.crossingSet F (Net.tag U) ⊆ A :=
      a.through_both hr hu ht.2.2.2.1 h.1 h.2
    have h4 : g.crossingSet A (Net.tag S) ⊆ g.crossingSet F (Net.tag U) := by
      intro e he
      obtain ⟨he,hj⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(support_sub ..) he,(mem_filter.mp (hK
        (mem_filter.mpr ⟨mem_union_right _ (mem_union_left _ he),hj⟩))).2⟩
    have h5 : 0 < g.width A (Net.tag S) := by
      obtain ⟨e,he⟩ := card_pos.mp (a.also_crosses hp i (a.side_still ht.1 hx hs hx'))
      obtain ⟨hm,hj⟩ := mem_filter.mp (h₀ he)
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨h3 (mem_filter.mpr
        ⟨(mem_filter.mp hm).1,hj⟩),(mem_filter.mp he).2⟩⟩
    have h6 : g.width A (Net.tag S)≠1 := a.no_end_inner hp hs ht.2.2.2.1
    have h7 : g.width F (Net.tag U) ≤ g.width A (Net.tag S) := by have := h.1;omega
    rw [←eq_of_subset_of_card_le h4 h7]
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    exact (mem_filter.mp (hK (mem_filter.mpr ⟨mem_union_right _ (mem_union_left _ he),hj⟩))).1
  next => exact h₁
end Docket
end Era
end
end R85
