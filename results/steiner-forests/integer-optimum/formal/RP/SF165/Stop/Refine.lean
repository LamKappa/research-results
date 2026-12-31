import RP.SF165.Stop.OfferGain

/-! Recut at the end of a prefix. Give singleton receipts to all
points suppressed from the future list. Gains of different surviving
pieces are then additive for every later state of the real clock. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable [Fintype E] {Y₀ : Type} {A₀ : Flow V Y₀} {z : Y₀}
  {J : Type} {G : Finset J} {C : J → Finset V}

omit [Fintype E] in
theorem Allows.prior (h : Allows g N p M S a) (hb : M ⊆ B) : Allows g N p B S a :=
  fun _ _ hX => h _ _ (hb.trans hX)

omit [Fintype E] [Fintype V] in
theorem partition (hd : Set.PairwiseDisjoint (↑G : Set J) C) (B : Finset V) (p : V → ℚ) :
    (∑ i ∈ G, ∑ v ∈ C i ∩ B, p v) = ∑ v ∈ G.biUnion C ∩ B, p v := by
  have hs : Set.PairwiseDisjoint (↑G : Set J) (fun i => C i ∩ B) :=
    fun _ hi _ hj hn => (hd hi hj hn).mono inter_subset_left inter_subset_left
  rw [← sum_biUnion hs]
  exact sum_congr (by ext; simp; tauto) fun _ _ => rfl

theorem split_credit (hp : ∀ v, 0 ≤ p v) (hs : B ⊆ S) (hu : U ⊆ B)
    (hd : Set.PairwiseDisjoint (↑G : Set J) C) (hc : U ⊆ G.biUnion C)
    (he : G.biUnion C ⊆ S) (A₀ : Flow V Y₀) (z : Y₀) :
    (∑ j ∈ G, credit g N p A₀ (C j) (C j ∩ U) z) ≤ credit g N p A₀ S B z := by
  let Y := new A₀ U z
  let L := new A₀ B z
  let W := S \ Y
  let M := S \ L
  let fee (i : J) := increment g N p (old A₀ (C i) (C i ∩ U) z) (C i)
  have hy : Y ⊆ L := inter_subset_inter hu (Subset.refl _)
  have hl : L ⊆ S := inter_subset_left.trans hs
  have hw : W \ M = L \ Y := by
    ext v
    simp only [M,W,mem_sdiff]
    exact ⟨fun h => ⟨by by_contra hn;exact h.2 ⟨h.1.1,hn⟩,h.1.2⟩,
      fun h => ⟨⟨hl h.1,h.2⟩,fun h' => h'.2 h.1⟩⟩
  have hh (i) (hi : i ∈ G) : Allows g N p W (C i) (fee i) := by
    apply (accomplished g N p (old A₀ (C i) (C i ∩ U) z) (C i)).prior
    intro v hv
    obtain ⟨hc',hneg⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨he (mem_biUnion.mpr ⟨i,hi,hc'⟩),fun h' => hneg
      (mem_inter.mpr ⟨mem_inter.mpr ⟨hc',(mem_inter.mp h').1⟩,(mem_inter.mp h').2⟩)⟩
  have hb := (singletons g N hp M W).after (Allows.family G C fee hh) subset_union_right
  have hsub : S ⊆ M ∪ (W ∪ G.biUnion C) := by
    intro v hv
    by_cases h : v ∈ Y
    · exact mem_union_right _ (mem_union_right _ (hc (mem_inter.mp h).1))
    exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩))
  have hlow := increment_le (hb.less hp hsub)
  rw [hw,sum_sdiff_eq_sub hy] at hlow
  have hmass : (∑ i ∈ G, A₀.alone p (C i ∩ U) z) = ∑ v ∈ Y, p v := by
    simp only [Flow.alone]
    rw [partition hd U,inter_eq_right.mpr hc]
    exact new_value A₀ p U z
  unfold credit
  rw [sum_sub_distrib,hmass,new_value A₀ p B z]
  change _ - (∑ i ∈ G, fee i) ≤ (∑ v ∈ L, p v) - increment g N p M S
  linarith only [hlow]

end
end R65.Stop.NetCost
