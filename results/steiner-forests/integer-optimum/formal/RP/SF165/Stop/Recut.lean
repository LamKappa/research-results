import RP.SF165.Stop.Crop
import RP.SF165.Stop.Refine

/-! Each surviving component is stable on its own list. The old
partition, including the possible first mark of each piece, is kept
when applying the recursive second-point comparison. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v r : V} {p q d : V → ℚ} {w : E → ℚ} {a b t : ℚ}

namespace Body
open Cut Cut.Scan
variable {c : Scan V E} {f : Preference V} {n : ℕ}

variable {j : V} {Y₀ : Type} {A₀ : Flow V Y₀}

variable [Fintype E]

def rootOrder (g : Net V E D) (N : Finset E) (p : V → ℚ) (A₀ : Flow V Y₀)
    (c : Scan V E) (j : V) (B : Finset V) :=
  NetCost.offer g N p A₀ c.support B (baseline g c) (∑ v ∈ c.tails j, p v)

def nextCard (g : Net V E D) (N : Finset E) (p : V → ℚ)
    (A₀ : Flow V Y₀) (f : Preference V) (F : Finset E) (S L U : Finset V) :=
  card g N p A₀ f (g.partEdges F F U) (sectionNames S U) (sectionNames S U ∩ L)

theorem component_sum (g : Net V E D) (N : Finset E) (p : V → ℚ)
    (A₀ : Flow V Y₀) (f : Preference V) (F : Finset E) (S L : Finset V) :
    (∑ U ∈ g.parts F, (nextCard g N p A₀ f F S L U).amount) =
      (∑ v ∈ S, p v) - g.score F (Band.masked p S) := by
  dsimp only [nextCard,card,NetCost.offer]
  rw [sum_sub_distrib,mass_score,← sum_biUnion (disjoint g F S),full]

namespace Crop
variable (h : Crop g N p c f j B)
include h

omit [Fintype E] in
theorem successor (hx : X ⊆ c.tails j) (hF : F ⊆ c.edges)
    (hs : g.Stable F (Band.masked p (c.retainedNames f j X)))
    (he : ∀ v ∈ c.retainedNames f j X, v ∉ insert j X →
      ∀ u ∈ c.retainedNames f j X, g.walk F v u → f.key u ≤ f.key v)
    (hu : U ∈ g.parts F) :
    let S := sectionNames (c.retainedNames f j X) U
    Sound g N p f (g.partEdges F F U) S (S ∩ insert j X) := by
  intro S
  have hb : S ⊆ c.support := inter_subset_left.trans (retained_sub h.visible h.other hx f)
  refine ⟨(g.owned_sub ..).trans (hF.trans h.act.legal),
    piece_forest hs.forest (g.owned_sub ..),
    fun _ hv _ hw => g.owned_joins hu _ (mem_inter.mp hv).2 _ (mem_inter.mp hw).2,
    stands hu hs,?_,?_,inter_subset_left,?_⟩
  · intro v hv
    exact (mem_filter.mp (hb hv)).2.trans_eq (congrFun h.act.price v)
  · rw [← h.act.price]
    exact h.order.shrink (hb.trans (live_sub ..))
  intro v hv hn
  have hnot : v ∉ insert j X := fun h' => hn (mem_inter.mpr ⟨hv,h'⟩)
  exact ⟨hv,fun _ hw => he _ (mem_inter.mp hv).1 hnot _ (mem_inter.mp hw).1
    (g.same_part hu (mem_inter.mp hv).2 (mem_inter.mp hw).2)⟩

omit [Fintype E] in
theorem later (hx : X ⊆ c.tails j) (_hu : U ∈ g.parts F)
    (hc : let S := sectionNames (c.retainedNames f j X) U
          Sound g N p f (g.partEdges F F U) S (S ∩ insert j X)) :
    f.afterTwo (sectionNames (c.retainedNames f j X) U) ⊆ X ∩ U := by
  let S := sectionNames (c.retainedNames f j X) U
  have hb : S ⊆ c.names :=
    inter_subset_left.trans ((retained_sub h.visible h.other hx f).trans (live_sub ..))
  intro v hv
  have hv' := f.after_sub S hv
  have hm : v ∈ S ∩ insert j X := by
    by_contra hn
    exact (hc.paid _ hv' hn).outside hv
  have hh : v ∈ f.afterTwo c.names := Preference.outer hb hv
  rw [Preference.after_two h.head h.second] at hh
  exact mem_inter.mpr ⟨(mem_insert.mp (mem_inter.mp hm).2).resolve_left (mem_erase.mp hh).1,
    (mem_inter.mp hv').2⟩

theorem splice (A₀ : Flow V Y₀) (hD : a ≤ ∑ v ∈ c.tails j, c.lastLeaf f v) :
    Offer.Splice (Good g N p A₀ f) (rootOrder g N p A₀ c j B)
      j (c.tails j) p (c.lastLeaf f) a := by
  refine ⟨h.pending (mem_insert_self _ _),(subset_insert _ _).trans h.pending,rfl,hD,?_⟩
  intro X hx
  let S := c.retainedNames f j X
  let L := insert j X
  obtain ⟨F,hF,hS,hcost,hhead⟩ := h.stable_recut hx
  have hc (U) (hu : U ∈ g.parts F) := h.successor hx hF hS hhead hu
  refine ⟨Finset V,g.parts F,nextCard g N p A₀ f F S L,?_,?_,?_,?_⟩
  · intro U hu
    refine ⟨⟨_,_,_,hc U hu,rfl⟩,?_⟩
    simp only [nextCard,card,NetCost.offer,L,subset_iff,mem_inter,mem_insert]
    exact fun _ hv => hv.2
  · rw [component_sum]
    exact hcost
  · rw [← g.sum_parts F X p]
    apply sum_le_sum
    intro U hu
    exact sum_le_sum_of_subset_of_nonneg (h.later hx hu (hc U hu)) (fun _ _ _ => h.act.pnn _)
  intro y
  have hl : L ⊆ B := (insert_subset_insert _ hx).trans h.pending
  have hu : L ⊆ S := subset_union_left.trans (subset_insert _ _)
  refine NetCost.split_credit (g:=g) (N:=N) h.act.pnn h.sub hl (disjoint g F S)
    (by rw [full];exact hu) (by rw [full];exact retained_sub h.visible h.other hx f) A₀ y

end Crop

end Body

end
end R65.Stop
