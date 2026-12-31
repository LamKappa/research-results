import DD.Scale.Grow
import DD.Scale.Project
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Network V E} {w : E → ℚ} {F H P : Finset E} {T B : Finset V}
  {a : ℝ} {b : ℚ} {r y : V} {f g j : V → V} {vs : List V} {es : List E}

def comparisonCost (G : Network V E) (c : E → ℝ) (T : Finset V) (F : Finset E)
    (a b : ℝ) (f j : V → V) (B : Finset V) :=
  bill c (slice G c F b B \ pool G c F a T f) +
  ((size B f:ℝ)-1)*a + ((size B j:ℝ)-1)*b

theorem spoke_cost (p : ∀ i, 0 ≤ w i) (bn : 0 ≤ b)
    (av : ∀ v, v ∈ vs) (ea : ∀ e, e ∈ es)
    (m : r ∈ B) (k : size B (colors G f r vs es P) ≤ size B j) :
    ∃ A, spans (augment G f r) A (insert r (B.image f)) ∧
      bill (fee (charge w b)) A ≤ bill (fee w) P + ((size B j:ℝ)-1)*b := by
  let v := colors G f r vs es P
  let U := (B.image v).erase (v r)
  have few : (U.card:ℝ) ≤ (size B j:ℝ)-1 := by
    have eq : U.card+1 = size B v := card_erase_add_one (mem_image_of_mem _ m)
    rw [le_sub_iff_add_le];exact_mod_cast eq.trans_le k
  have keep (x : V) (hx : x ∈ B) : v x ∈ insert (v r) (U.image v) := by
    by_cases t : v x = v r
    · exact mem_insert.mpr (.inl t)
    · have value : v (v x) = v x := name_fix .. 
      exact mem_insert_of_mem (mem_image.mpr ⟨v x,mem_erase.mpr ⟨t,mem_image_of_mem _ hx⟩,value⟩)
  exact ⟨record P vs.toFinset U r,contracted_spans av ea keep,
    (upper_bill p bn _ _ _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right few (by exact_mod_cast bn : (0:ℝ) ≤ b)))⟩

theorem compare_cost (s : Band G (fee w) H T f g a b) (k : F ⊆ H)
    (q : Level G (fee w) T F b j) (m : r ∈ bucket T g y)
    (av : ∀ v, v ∈ vs) (ea : ∀ e, e ∈ es) :
    ∃ A, spans (augment G f r) A (insert r ((bucket T g y).image f)) ∧
      bill (fee (charge w b)) A ≤ comparisonCost G (fee w) T F a b f j (bucket T g y) := by
  let B := bucket T g y
  have p : ∀ i, 0 ≤ w i := by
    intro i;have h := s.nn i;unfold fee at h;exact_mod_cast h
  have bn : 0 ≤ b := by exact_mod_cast s.b0.le
  obtain ⟨P,_,close,v⟩ := s.purchase k av ea ⟨r,m⟩ r
  let label := colors G f r vs es P
  have same : ∀ x ∈ B, ∀ z ∈ T, j x = j z → z ∈ B := by
    intro x hx z hz e
    have t := q.factor s.big k le_rfl e
    exact inside.mpr ⟨hz,t.symm.trans (inside.mp hx).2⟩
  have le : size B label ≤ size B j := by
    refine coarser ?_
    intro x hx z _ e
    exact q.traces label B same close hx e
  obtain ⟨A,t,h⟩ := spoke_cost p bn av ea m le
  exact ⟨A,t,h.trans (add_le_add v le_rfl)⟩

end
end DD.Scale
