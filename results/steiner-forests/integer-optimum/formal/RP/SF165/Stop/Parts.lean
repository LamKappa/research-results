import RP.SF165.Stop.Physical

/-! Decomposing a real-price stable forest into arbitrary many smaller
valid comparison trees. Vertices outside the retained list have zero
new prize, but their original edges remain available for routing. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v r : V} {p q d : V → ℚ} {w : E → ℚ} {a b t : ℚ}

namespace Body

def sectionNames (A U : Finset V) := A ∩ U

theorem full {A : Finset V} (g : Net V E D) (F : Finset E) :
    (g.parts F).biUnion (sectionNames A) = A := by
  ext v
  constructor
  · intro h
    obtain ⟨U,_,hu⟩ := mem_biUnion.mp h
    exact (mem_inter.mp hu).1
  exact fun hv => mem_biUnion.mpr ⟨_,g.mem_parts F v,mem_inter.mpr ⟨hv,g.block_self _ _⟩⟩

theorem disjoint (g : Net V E D) (F : Finset E) (A : Finset V) :
    Set.PairwiseDisjoint (↑(g.parts F) : Set (Finset V)) (sectionNames A) := by
  intro U hu W hw hne
  apply disjoint_left.mpr
  intro v hv hv'
  exact hne (((g.eq_of_in_part hu v).mp (mem_inter.mp hv).2).trans
    ((g.eq_of_in_part hw v).mp (mem_inter.mp hv').2).symm)

omit [Fintype V] in
theorem masked_peak (p : V → ℚ) (A U : Finset V) :
    peak (Band.masked p A) U = peak p (sectionNames A U) := by
  apply le_antisymm
  · apply peak_le (peak_nn _ _)
    intro x hx
    by_cases ha : x ∈ A
    · rw [Band.masked,ite_eq_left ha]
      exact le_peak _ (mem_inter.mpr ⟨ha,hx⟩)
    rw [Band.masked,ite_eq_right ha]
    exact peak_nn _ _
  apply peak_le (peak_nn _ _)
  intro x hx
  obtain ⟨ha,hu⟩ := mem_inter.mp hx
  have he : p x = Band.masked p A x := (ite_eq_left ha).symm
  exact he.trans_le (le_peak _ hu)

theorem mass_rent (g : Net V E D) (F : Finset E) (A : Finset V) (p : V → ℚ) :
    (∑ U ∈ g.parts F, peak p (sectionNames A U)) = NetCost.rent g F A p :=
  sum_congr rfl fun _ _ => (masked_peak ..).symm

theorem mass_score (g : Net V E D) (F : Finset E) (A : Finset V) (p : V → ℚ) :
    (∑ U ∈ g.parts F, (g.bill (g.partEdges F F U)+peak p (sectionNames A U))) =
      g.score F (Band.masked p A) := by
  rw [sum_add_distrib,g.owned_bill,mass_rent]
  rfl

def Stands (g : Net V E D) (F : Finset E) (A : Finset V) (p : V → ℚ) :=
  ∀ T ⊆ F, g.bill T + peak p A ≤ NetCost.rent g (F \ T) A p

theorem stands (hu : U ∈ g.parts F) (h : g.Stable F (Band.masked p A)) :
    Stands g (g.partEdges F F U) (sectionNames A U) p := by
  intro T ht
  obtain ⟨r,hr⟩ := g.nonempty_part hu
  obtain ⟨B,hb,ha,hcost⟩ := g.deletion_bound hu ht h hr
  have hi : g.independent (g.partEdges F F U \ T) (B ∩ A) := by
    intro x hx y hy hw
    have he := g.lift_walk hw (sdiff_subset_sdiff (g.owned_sub _ _ _) (Subset.refl T))
    exact ha _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1
      (g.all_faces _ _ _ he (Subset.refl _))
  have hs : B ∩ A ⊆ sectionNames A U :=
    fun _ hv => mem_inter.mpr ⟨(mem_inter.mp hv).2,hb (mem_inter.mp hv).1⟩
  rw [masked_peak p A] at hcost
  change _ ≤ Band.value (Band.masked p A) B at hcost
  rw [Band.mask_bill] at hcost
  exact hcost.trans (NetCost.lower hs hi p)

omit [Fintype V] [DecidableEq V] in
theorem piece_forest (h : g.forest F) (hr : R ⊆ F) : g.forest R := by
  intro i hi hw
  exact h _ (hr hi) (g.lift_walk hw (erase_subset_erase _ hr))

theorem no_loss (hf : g.forest F) (hj : g.joins F A)
    (hs : Stands g F A p) (hr : r ∈ A) (hp : ∀ v, 0 ≤ p v) :
    Cut.Stable (g.face F r) F A p g.cost := by
  intro T ht
  rw [Cut.gain,sub_nonpos,← price hf hj hr ht hp]
  exact hs _ ht

end Body

end
end R65.Stop
