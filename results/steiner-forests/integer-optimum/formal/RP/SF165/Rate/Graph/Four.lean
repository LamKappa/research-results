import RP.SF165.Rate.Graph.CutCount
import RP.SF165.Rate.Graph.Bridge

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h g i : E}
  {Z : Zone G h} {S X : Finset V}

theorem split_four (c : Code G v) (hg : Z.Bridge v g) (hs : Z.Split S) :
    4 ≤ ((Z.along S).erase g).card := by
  obtain ⟨X,hX,hx⟩ := (bridge_iff c hg.1).mp hg.2
  obtain ⟨l,_,hl,_,_⟩ := bridge_sides c hX hx
  obtain ⟨h₁,h₂⟩ := side_pieces c hs.front hl
  let A := (Z.along (S ∩ X)).erase g
  let B := (Z.along (S \ X)).erase g
  have fix {e} (hne : e ≠ g) (hi : e ∈ Z.inside) : G.a e ∈ X ↔ G.b e ∈ X :=
    G.outside.mp fun hu => hne (mem_singleton.mp (hx ▸ mem_along.mpr ⟨hi,hu⟩))
  have ha (e) (he : e ∈ A) : e ∈ (Z.along S).erase g ∧ G.a e ∈ X := by
    obtain ⟨hn,ht⟩ := mem_erase.mp he
    obtain ⟨hi,hw⟩ := mem_along.mp ht
    have h := G.mem_cut.mp hw
    simp only [mem_inter,fix hn hi] at h
    exact ⟨mem_erase.mpr ⟨hn,mem_along.mpr ⟨hi,G.mem_cut.mpr (by tauto)⟩⟩,
      (fix hn hi).mpr (by tauto)⟩
  have hb (e) (he : e ∈ B) : e ∈ (Z.along S).erase g ∧ G.a e ∉ X := by
    obtain ⟨hn,ht⟩ := mem_erase.mp he
    obtain ⟨hi,hw⟩ := mem_along.mp ht
    have h := G.mem_cut.mp hw
    simp only [mem_sdiff,fix hn hi] at h
    exact ⟨mem_erase.mpr ⟨hn,mem_along.mpr ⟨hi,G.mem_cut.mpr (by tauto)⟩⟩,
      fun h₀ => by have hh := (fix hn hi).mp h₀; tauto⟩
  have hd : Disjoint A B :=
    disjoint_left.mpr fun e a b => (hb e b).2 (ha e a).2
  have ht : A ∪ B ⊆ (Z.along S).erase g :=
    union_subset (fun _ ht => (ha _ ht).1) (fun _ ht => (hb _ ht).1)
  have hc := card_le_card ht
  rw [card_union_of_disjoint hd] at hc
  exact (Nat.add_le_add (no_single_remainder c hg h₁) (no_single_remainder c hg h₂)).trans hc

theorem no_bridge_high (c : Code G v) (hg : Z.Bridge v g) (ha : Z.High i) : False := by
  obtain ⟨S,hs,ht,_⟩ := ha
  have he := (split_four c hg hs).trans (card_le_card (erase_subset _ _))
  omega

theorem high_of_three (c : Code G v) (hs : S ⊆ Z.nodes)
    (h : ∑ e ∈ Z.along S,v e = v h) (ht : (Z.along S).card=3) (hi : i ∈ Z.along S) :
    Z.High i := by
  rcases split_or c hs h with he|he
  · exact ⟨_,he,ht,hi⟩
  exact ⟨_,he,by rw [Z.along_flip];exact ⟨ht,hi⟩⟩

end
end R65.Rate.Graph.Zone
