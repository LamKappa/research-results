import RP.SF165.Rate.Graph.Separation

namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M}
  {h e : E} {Z U : Zone G h} {S : Finset V} {A : Finset E}

def visible (v : E → M) (h : E) (A : Finset E) := A.filter fun e => v e ∉ whole v h

@[simp] theorem visible_mem : e ∈ visible v h A ↔ e ∈ A ∧ v e ∉ whole v h := mem_filter

theorem visible_pair (hs : ∑ i ∈ A,v i ∈ whole v h)
    (hn : (visible v h A).Nonempty) : 2 ≤ (visible v h A).card := by
  have hpos := card_pos.mpr hn
  by_contra! hlt
  obtain ⟨i,he⟩ := card_eq_one.mp (show (visible v h A).card=1 by omega)
  have hv : i ∈ visible v h A := by rw [he]; simp
  have ht : ∑ e ∈ A \ visible v h A,v e ∈ whole v h := by
    apply sum_mem
    intro e hh
    obtain ⟨he,hn⟩ := mem_sdiff.mp hh
    by_contra hu
    exact hn (visible_mem.mpr ⟨he,hu⟩)
  rw [← sum_sdiff (filter_subset _ _ : visible v h A ⊆ A)] at hs
  change (∑ i ∈ A \ visible v h A,v i) + (∑ i ∈ visible v h A,v i) ∈ whole v h at hs
  have hu := (whole v h).add_mem ht hs
  rw [add_self_cancel,he,sum_singleton] at hu
  exact (visible_mem.mp hv).2 hu

theorem visible_not_rim (he : e ∈ visible v h A) : e ∉ rim v h :=
  fun ht => (visible_mem.mp he).2 (row_mem v ht)

theorem one_zone (c : Code G v) (h : E) (S : Finset V)
    (hn : (visible v h (G.cut S)).card ≤ 3) :
    ∃ Z : Zone G h,visible v h (G.cut S) ⊆ Z.inside := by
  rcases (visible v h (G.cut S)).eq_empty_or_nonempty with he|⟨i,hi⟩
  · obtain ⟨Z,_⟩ := c.block h (G.a_mem h)
    exact ⟨Z,by rw [he];exact empty_subset _⟩
  obtain ⟨Z,hZ⟩ := Zone.exists_block c (visible_not_rim hi)
  have aux {U : Zone G h} {j : E} (hj : j ∈ visible v h (G.cut S)) (hU : j ∈ U.inside) :
      2 ≤ (visible v h (U.along S)).card :=
    visible_pair (U.local_span c S)
      ⟨j,visible_mem.mpr ⟨Zone.mem_along.mpr ⟨hU,(visible_mem.mp hj).1⟩,(visible_mem.mp hj).2⟩⟩
  have sub (U : Zone G h) : visible v h (U.along S) ⊆ visible v h (G.cut S) :=
    filter_subset_filter _ inter_subset_right
  refine ⟨Z,?_⟩
  intro j hj
  obtain ⟨U,hU⟩ := Zone.exists_block c (visible_not_rim hj)
  by_contra bad
  have hd : Disjoint (visible v h (Z.along S)) (visible v h (U.along S)) := by
    apply disjoint_left.mpr
    intro k ha hb
    have hz := (Zone.mem_inside.mp (Zone.mem_along.mp (visible_mem.mp ha).1).1).2.1
    have hu := (Zone.mem_inside.mp (Zone.mem_along.mp (visible_mem.mp hb).1).1).2.1
    exact bad ((Zone.eq_of_shared hz hu).symm ▸ hU)
  have hh := card_le_card (union_subset (sub Z) (sub U))
  rw [card_union_of_disjoint hd] at hh
  have h₁ := aux hi hZ
  have h₂ := aux hj hU
  omega

end
end R65.Rate.Graph
