import RP.SF167.Execution

namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D R : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G T : Finset E} {l : V → Bit} {d e : D} {i j : E}
    {A B : Finset R} {Z : R → Stamp V} {σ : Mask D}


def crossingSet (g : Net V E D) (F : Finset E) (l : V → Bit) :=
  F.filter fun e => g.jump l e ≠ 0
def width (g : Net V E D) (F : Finset E) (l : V → Bit) := (g.crossingSet F l).card
def multiOwner (g : Net V E D) (P F : Finset E) (σ : Mask D) :=
  ∃ d e, σ d ≠ 0 ∧ σ e ≠ 0 ∧ g.target P F d ≠ g.target P F e

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem onlyOne_iff : g.onlyOne F l ↔ g.width F l = 1 := by
  constructor
  · rintro ⟨e,he,hn,hu⟩
    apply card_eq_one.mpr
    refine ⟨e,?_⟩
    ext i
    rw [mem_singleton,crossingSet,mem_filter]
    constructor
    · exact fun ha => by by_contra h; exact ha.2 (hu _ ha.1 h)
    · rintro rfl; exact ⟨he,hn⟩
  · intro h
    obtain ⟨e,he⟩ := card_eq_one.mp h
    have hm : e ∈ g.crossingSet F l := he.symm ▸ mem_singleton_self _
    refine ⟨e,(mem_filter.mp hm).1,(mem_filter.mp hm).2,?_⟩
    intro i hi hne
    by_contra hd
    have hh : i ∈ g.crossingSet F l := mem_filter.mpr ⟨hi,hd⟩
    rw [he] at hh
    exact hne (mem_singleton.mp hh)

omit [DecidableEq V] in
theorem touched_by (hf : g.Minimal P F) (hp : g.closed P l) (hd : g.sig l d ≠ 0) :
    ∃ i ∈ g.crossingSet F l, g.target P F d = g.owner P F i := by
  obtain ⟨s,hs⟩ := g.routes_of_completion hf.serves
  by_contra! h
  apply hd
  rw [hs _ hp]
  apply sum_eq_zero
  intro i hi
  by_cases hv : g.jump l i = 0
  · rw [hv,zero_mul]
  by_cases h0 : s i d = 0
  · rw [h0,mul_zero]
  exact (h _ (mem_filter.mpr ⟨hi,hv⟩) (g.owned hf hs hi h0)).elim

omit [DecidableEq V] in
theorem distinct_touches (hf : g.Minimal P F) (hp : g.closed P l)
    (hm : g.multiOwner P F (g.sig l)) :
    ∃ i ∈ g.crossingSet F l, ∃ j ∈ g.crossingSet F l, g.owner P F i ≠ g.owner P F j := by
  obtain ⟨d,e,hd,he,hn⟩ := hm
  obtain ⟨i,hi,he'⟩ := touched_by hf hp hd
  obtain ⟨j,hj,hd'⟩ := touched_by hf hp he
  exact ⟨i,hi,j,hj,by rwa [← he',← hd']⟩

omit [DecidableEq V] in
theorem mixed_width (hf : g.Minimal P F) (hp : g.closed P l)
    (hm : g.multiOwner P F (g.sig l)) : 2 ≤ g.width F l := by
  obtain ⟨i,hi,j,hj,hne⟩ := distinct_touches hf hp hm
  by_contra! h
  have hc : (g.crossingSet F l).card ≤ 1 := Nat.le_of_lt_succ h
  exact hne (congrArg _ (card_le_one.mp hc _ hi _ hj))

omit [DecidableEq V] in
theorem mixed_pair (hf : g.Minimal P F) (hp : g.closed P l)
    (hm : g.multiOwner P F (g.sig l)) (hw : g.width F l = 2) :
    ∃ i j, g.Two P F l i j := by
  obtain ⟨i,hi,j,hj,hne⟩ := distinct_touches hf hp hm
  have hn : i ≠ j := fun h => hne (congrArg _ h)
  have hs : {i,j} ⊆ g.crossingSet F l := insert_subset hi (singleton_subset_iff.mpr hj)
  have he := eq_of_subset_of_card_le hs (by
    change g.width F l ≤ _
    simp [hw,hn])
  refine ⟨i,j,mem_filter.mp hi,mem_filter.mp hj,?_,hne⟩
  intro e he' he1 he2
  by_contra h
  have hc : e ∈ g.crossingSet F l := mem_filter.mpr ⟨he',h⟩
  rw [← he] at hc
  simp [he1,he2] at hc

omit [DecidableEq V] [Fintype V] in
theorem width_pos (hf : g.completes P F) (hp : g.closed P l) (hn : g.sig l ≠ 0) :
    0 < g.width F l := by
  obtain ⟨i,hi,he⟩ := g.crosses hf hp hn
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem width_mono (h : T ⊆ F) (l : V → Bit) : g.width T l ≤ g.width F l :=
  card_le_card (filter_subset_filter _ h)

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem width_sum (g : Net V E D) (F : Finset E) (l : V → Bit) :
    (g.width F l:ℚ) = ∑ i ∈ F, g.cap l i := by
  rw [width,crossingSet]
  have he (i : E) : g.cap l i = if g.jump l i ≠ 0 then 1 else 0 := by simp [cap]
  rw [sum_congr rfl (fun i _ => he i),sum_boole]

end
end R67.Net
