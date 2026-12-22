import RP.SF167.LiftGraph

namespace R67.Lift
open Finset
open scoped Classical
noncomputable section

variable {V E D I : Type} [DecidableEq E] [Fintype I]
    {g : Net V E D} {P : Finset E} {σ : I → Mask D}

def raw (P : Finset E) : Arc E D I → Finset E
  | (.inl e,_) => if e ∈ P then ∅ else {e}
  | (.inr _,_) => ∅
def strip (P : Finset E) (J : Finset (Arc E D I)) := J.biUnion (raw P)
def supply (P : Finset E) (T : Finset (Chord E I)) (J : Finset (Arc E D I)) :=
  strip P J ∪ (T.image Prod.fst \ P)
def test (x : Chord E I) := x.2.1-x.2.2

omit [Fintype I] in
theorem raw_cost (g : Net V E D) (P : Finset E) (x : Arc E D I) :
    g.bill (raw P x) = toll g P x := by
  rcases x with ⟨e|d,j⟩
  · by_cases h : e ∈ P <;> simp [toll,raw,h,Net.bill]
  simp [toll,raw,Net.bill]

omit [Fintype I] in
theorem charged {x : E} {J : Finset (Arc E D I)} {a : Mask I}
    (h : (Sum.inl x,a) ∈ J) : x ∈ P ∪ strip P J := by
  by_cases he : x ∈ P
  · exact mem_union_left _ he
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,h,by simp [raw,he]⟩)

omit [Fintype I] in
theorem unpaid (P : Finset E) (T : Finset (Chord E I)) (J : Finset (Arc E D I)) :
    Disjoint P (supply P T J) := by
  apply disjoint_left.mpr
  intro e he hx
  rcases mem_union.mp hx with h|h
  · obtain ⟨⟨u|p,l⟩,_,hg⟩ := mem_biUnion.mp h
    · by_cases hh : u ∈ P
      · simp [raw,hh] at hg
      have h₀ : e=u := by simpa [raw,hh] using hg
      exact hh (h₀ ▸ he)
    simp [raw] at hg
  exact (mem_sdiff.mp h).2 he

variable [DecidableEq D] [QCode D] [QCode E] [QCode I] [QCode V]
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]

omit [Fintype D] in
theorem strip_cost (J : Finset (Arc E D I)) : g.bill (strip P J) ≤ (lift g P σ).bill J := by
  induction J using Finset.induction_on with
  | empty => simp [strip,Net.bill]
  | @insert i J hi ih =>
    rw [strip,biUnion_insert]
    apply (g.union_le ..).trans
    rw [raw_cost]
    conv => rhs; rw [Net.bill,sum_insert hi]
    exact add_le_add le_rfl ih

omit [Fintype D] in
theorem supply_cost (J : Finset (Arc E D I)) (T : Finset (Chord E I)) :
    g.bill (supply P T J) ≤ (lift g P σ).bill J + g.bill ((T.image Prod.fst) \ P) :=
  (g.union_le ..).trans (add_le_add_left (strip_cost ..) _)

def dot (w : Mask I) : Mask I →ₗ[Bit] Bit where
  toFun z := pair z w
  map_add' u v := by simp [pair,add_mul,sum_add_distrib]
  map_smul' a z := by simp [pair,mul_assoc,mul_sum]

omit [Fintype D] in
theorem restored {T : Finset (Chord E I)} {J : Finset (Arc E D I)}
    (ht : generates σ (T.image test))
    (hw : (lift g P σ).onNames T J) :
    detects g P (supply P T J) (rows σ univ) := by
  intro l hp hq hu
  obtain ⟨w,hx⟩ := representing hu
  let c := fun v : Vertex V I => l v.1-dot w v.2
  have he : (lift g P σ).closed J c := by
    rintro ⟨e|d,a⟩ hi
    · have hl := g.closed_union.mpr ⟨hp,hq⟩
      have hm : e ∈ P ∪ supply P T J :=
        union_subset_union (Subset.refl P) subset_union_left (charged hi)
      change l (g.ends e).1 - dot w a = l (g.ends e).2 - dot w a
      rw [hl _ hm]
    have hh : dot w (col σ d) = l (g.ask d).1-l (g.ask d).2 := hx d
    change l (g.ask d).1 - dot w a =
      l (g.ask d).2-dot w (a-col σ d)
    rw [map_sub,hh]
    abel
  have h₁ : ∀ z ∈ T.image test,pair z w=0 := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have hc := (lift g P σ).walk_const (hw j hj) he
    change l (g.ends j.1).1-dot w j.2.1=l (g.ends j.1).2-dot w j.2.2 at hc
    have hl : l (g.ends j.1).1=l (g.ends j.1).2 := by
      by_cases h : j.1 ∈ P
      · exact hp _ h
      exact hq _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem _ hj,h⟩))
    rw [hl] at hc
    change dot w (j.2.1-j.2.2)=0
    rw [map_sub,sub_eq_zero]
    exact sub_right_injective hc
  funext d
  exact (hx d).symm.trans (ht w h₁ d)

end
end R67.Lift
