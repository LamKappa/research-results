import RP.SF165.Stop.Recompute

/-! Transitions preserve all physical grant and connectivity witnesses.
A bypass through an older class is expanded using its previous IDs. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}


namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

theorem Works.seen_sub (hL : d.Works s t L) : seen L ⊆ (d.shop t s).keys := by
  intro v hv
  obtain ⟨w,hw,he⟩ := Units.in_covered.mp hv
  exact (hL w hw).keys he

theorem Works.new_material (hL : d.Works s t L) : load L ⊆ d.ids := by
  intro e he
  obtain ⟨w,hw,hh⟩ := Units.in_covered.mp he
  exact inl_mem_disjSum.mp ((hL w hw).items (mem_toLeft.mp hh))

theorem Works.nn (hd : d.Ok) (hL : d.Works s t L) (x : V) :
    0 ≤ chosen d.p L x := by
  rcases lt_or_ge (chosen d.p L x) (d.p x) with h|h
  · obtain ⟨w,hw,_,he⟩ := discounted h
    exact (hL w hw).nonneg.trans_eq he.symm
  exact (hd.nn _).trans h

theorem higher (hs : d.Sound s) (hL : d.Works s t L)
    (hx : d.updated s L x < d.p x) :
    ∃ y ∈ d.points, d.rank x ≤ d.rank y ∧ d.p y ≤ d.updated s L x ∧
      d.g.walk (s.1.1 ∪ load L) x y := by
  by_cases hm : x ∈ s.1.2
  · by_cases he : d.who s x ∈ seen L
    · exact (hx.ne (d.roots_renew s L x hm he)).elim
    rw [updated,ite_eq_left hm,ite_eq_right he] at hx ⊢
    obtain ⟨y,hy,hr,hp,hw⟩ := hs.grant _ hx
    exact ⟨y,hy,hr,hp,d.g.lift_walk hw subset_union_left⟩
  rw [updated,ite_eq_right hm] at hx ⊢
  obtain ⟨w,hw,he,hb⟩ := discounted hx
  have hl : w.2.2 < (d.shop t s).prize x := hb.symm.trans_lt hx
  obtain ⟨_,_,y,hy,hr,hp,hxy⟩ := (hL w hw).grant _ he hl
  exact ⟨y,hy,hr,hp.trans_eq hb.symm,physical hs hL hw hxy⟩

theorem kept (hd : d.Ok) (hs : d.Sound s) (hL : d.Works s t L) :
    d.Sound (d.applyBatch s L) := by
  refine ⟨union_subset hs.legal hL.new_material,union_subset hs.active
    (hL.seen_sub.trans (hd.shop_ok hs t).o),?_,?_,?_,?_,fun _ hx => higher hs hL hx⟩
  · intro e he
    rcases mem_union.mp he with ho|hn
    · exact d.g.lift_walk (hs.connects e ho) subset_union_left
    obtain ⟨w,hw,hp⟩ := Units.in_covered.mp hn
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact physical hs hL hw ((hL w hw).connected e.1 ha e.2 hb)
  · intro x
    change 0 ≤ d.updated s L x
    unfold updated
    split
    · split
      · exact hd.nn _
      exact hs.nn _
    exact hL.nn hd _
  · intro x
    change d.updated s L x ≤ d.p x
    unfold updated
    split
    · split
      · exact le_rfl
      exact hs.cap _
    exact priced ..
  intro v hv
  have hm : v ∉ s.1.2 := fun h => hv (mem_union_left _ h)
  have he : v ∉ seen L := fun h => hv (mem_union_right _ h)
  change d.updated s L v = _
  rw [updated,ite_eq_right hm,unchanged he]

theorem fresh_next (d : Domain V E D)
    (s : State V E) (L : List (Contract V E)) :
    d.fresh (d.applyBatch s L) = d.fresh s \ seen L := by
  ext v
  simp [fresh,applyBatch,not_or,and_assoc]

theorem in_class (hw : w ∈ L) (hx : x ∈ w.1.2) (hy : y ∈ w.1.2) :
    d.g.jobGraph.walk (d.applyBatch s L).2.1 x y := by
  have he : (x,y) ∈ relate L := Units.in_covered.mpr ⟨w,hw,mem_product.mpr ⟨hx,hy⟩⟩
  exact d.g.jobGraph.walk_edge (mem_union_right s.2.1 he)

end Domain

end
end R65.Stop
