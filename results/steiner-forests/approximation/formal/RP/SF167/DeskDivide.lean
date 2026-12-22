import RP.SF167.DeskTemp
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}


/-- Every nontrivial separator on a strictly positive band is a prefix
in actual price order. -/
def lower (p : V → ℚ) (S : Finset V) (x : V) := S.filter fun y => p y ≤ p x

def cuts (p : V → ℚ) (S : Finset V) :=
  (S.image (lower p S)).filter (fun L =>
    L ⊂ S ∧ ∀ v ∈ L, ∀ w ∈ S \ L, gap * p v ≤ p w)

def below (p : V → ℚ) (S : Finset V) := (cuts p S).biUnion id

omit [Fintype V] in
theorem gap_strict (h : 0 < a) : a < gap * a := by
  unfold gap
  linarith

theorem contained (hp : ∀ x ∈ S, 0 < p x) (ha : A ⊂ S)
    (he : ∀ x ∈ A, ∀ y ∈ S \ A, gap * p x ≤ p y) : A ⊆ below p S := by
  intro x hx
  obtain ⟨v,hv,hm⟩ := exists_max_image A p ⟨x,hx⟩
  have h : lower p S v = A := by
    ext y
    constructor
    · intro hy
      obtain ⟨hs,hl⟩ := mem_filter.mp hy
      by_contra hn
      exact (gap_strict (hp _ (ha.1 hv))).not_ge ((he _ hv _ (mem_sdiff.mpr ⟨hs,hn⟩)).trans hl)
    intro hy
    exact mem_filter.mpr ⟨ha.1 hy,hm y hy⟩
  exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨mem_image.mpr ⟨v,ha.1 hv,h⟩,ha,he⟩,hx⟩

theorem lower_subset (p : V → ℚ) (S : Finset V) : below p S ⊆ S := by
  intro x hx
  obtain ⟨A,ha,h⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp ha).2.1.1 h

theorem strict (hp : ∀ x ∈ S, 0 < p x) (hn : S.Nonempty) : below p S ⊂ S := by
  refine ⟨lower_subset _ _,?_⟩
  intro h
  obtain ⟨x,hx,hm⟩ := exists_max_image S p hn
  obtain ⟨A,ha,he⟩ := mem_biUnion.mp (h hx)
  obtain ⟨_,hs,ht⟩ := mem_filter.mp ha
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hs.2
  exact (gap_strict (hp x hx)).not_ge ((ht _ he _ hy).trans (hm _ (mem_sdiff.mp hy).1))

theorem well_separated (p : V → ℚ) (S : Finset V) :
    Far p (below p S) (S \ below p S) := by
  refine ⟨disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx),?_⟩
  intro x hx y hy
  obtain ⟨A,ha,he⟩ := mem_biUnion.mp hx
  have h1 : y ∉ A := fun h => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨_,ha,h⟩)
  exact (mem_filter.mp ha).2.2 _ he _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,h1⟩)

theorem indivisible (hp : ∀ x ∈ S, 0 < p x) : ¬Separate p (S \ below p S) := by
  rintro ⟨A,hA,hn,hh⟩
  have h1 : below p S ∪ A ⊂ S := by
    refine ⟨union_subset (lower_subset _ _) (hA.1.trans sdiff_subset),?_⟩
    intro h
    exact hA.2 (fun y hy => (mem_union.mp (h (mem_sdiff.mp hy).1)).resolve_left (mem_sdiff.mp hy).2)
  have h2 (x) (hx : x ∈ below p S ∪ A) (y) (hy : y ∈ S \ (below p S ∪ A)) :
      gap * p x ≤ p y := by
    obtain ⟨hy',hny⟩ := mem_sdiff.mp hy
    have h3 : y ∈ S \ below p S := mem_sdiff.mpr ⟨hy',fun h => hny (mem_union_left _ h)⟩
    rcases mem_union.mp hx with h|h
    · exact (well_separated _ _).2 _ h _ h3
    exact hh _ h _ (mem_sdiff.mpr ⟨h3,fun h => hny (mem_union_right _ h)⟩)
  obtain ⟨x,hx⟩ := hn
  exact (mem_sdiff.mp (hA.1 hx)).2 (contained hp h1 h2 (mem_union_right _ hx))
end Desk
end
end R67.Net.Band
