import RP.Ticket.Pieces
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] [QCode I]
    {F : Fam I} {A X C Y : Finset I} {z : Stage I} {k m : ℕ}

def Stage.direct (z : Stage I) (F : Fam I) (k : ℕ) (i : I) :=
  F.filter fun X => i ∈ X ∧ ¬(z.options k X).Nonempty

omit [QCode I] in
theorem Stage.few_direct (hz : Good A F z m) (hb : bounded F (k+1)) {i : I} (hi : i ∈ z.held) :
    (z.direct F k i).card ≤ m := by
  refine (card_le_card ?_).trans (hz.size i)
  intro X hX
  obtain ⟨h,hiX,hbad⟩ := mem_filter.mp hX
  obtain ⟨C,hc,hiC,hcx⟩ := hz.cover _ hi X h hiX
  by_cases he : C=X
  · exact he ▸ hc
  exfalso
  have hs := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hcx,he⟩)
  have hl := hb _ h
  apply hbad
  exact ⟨C,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨i,hi,hc⟩,⟨i,hiC⟩,by omega⟩,hcx⟩⟩

structure Selection (I : Type) where
  kept : Finset I
  tests : I → Fam I

/-- A single family works simultaneously over all additive coefficient types,
in particular over the two element field. -/
def Detects (F : Fam I) (z : Selection I) :=
  ∀ (M : Type) [AddCommMonoid M] (g : I → M),
    (∀ i, i ∉ z.kept → g i = 0) →
    (∀ i ∈ z.kept, g i ≠ 0 → ∀ X ∈ z.tests i, (∑ j ∈ X, g j)=0) →
    ∀ X ∈ F, (∑ j ∈ X, g j)=0

structure Useful (A : Finset I) (F : Fam I) (z : Selection I) (n : ℕ) : Prop where
  subset : z.kept ⊆ A
  size : ∀ i ∈ z.kept, (z.tests i).card ≤ n
  check : ∀ i ∈ z.kept, ∀ X ∈ z.tests i, X ∈ F ∧ i ∈ X
  sees : Detects F z

def liftTests (z : Stage I) (F : Fam I) (k : ℕ) (t u : Selection I) (i : I) :=
  z.direct F k i ∪ (t.tests i).image (z.lifts F) ∪ (u.tests i).image (z.owner F k)

def merge (z : Stage I) (F : Fam I) (k : ℕ) (t u : Selection I) : Selection I :=
  ⟨z.held ∩ t.kept ∩ u.kept, liftTests z F k t u⟩

variable {t u : Selection I} {l r : ℕ}

theorem real_lift (hz : Good A F z m) (ht : Useful A (z.cores k) t l)
    (hu : Useful A (z.right F k) u r)
    {i : I} (hi : i ∈ (merge z F k t u).kept)
    (hx : X ∈ (merge z F k t u).tests i) : X ∈ F ∧ i ∈ X := by
  obtain ⟨⟨hi0,hi1⟩,hi2⟩ := (show (i ∈ z.held ∧ i ∈ t.kept) ∧ i ∈ u.kept by
    simpa only [merge,mem_inter] using hi)
  rcases mem_union.mp hx with h|h
  · rcases mem_union.mp h with hh|hh
    · exact ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2.1⟩
    obtain ⟨W,hw,rfl⟩ := mem_image.mp hh
    obtain ⟨h1,h2⟩ := ht.check _ hi1 _ hw
    obtain ⟨h3,h4,_⟩ := Stage.real hz h1
    exact ⟨h3,h4 h2⟩
  obtain ⟨W,hw,rfl⟩ := mem_image.mp h
  obtain ⟨h1,h2⟩ := hu.check _ hi2 _ hw
  obtain ⟨h3,_,he⟩ := Stage.owner_spec h1
  rw [← he] at h2
  exact ⟨h3,(mem_sdiff.mp h2).1⟩
end Tickets
