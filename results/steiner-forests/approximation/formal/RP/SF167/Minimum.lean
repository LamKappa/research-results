import RP.SF167.Least
import RP.SF167.LPSize

namespace R67.Matrix
open Finset RationalLP
noncomputable section
open scoped Classical
variable {E D : Type}

theorem minimum (M : Problem E D) (h : (realCosts M).Nonempty)
    (h0 : ∀ c ∈ realCosts M, 0 ≤ c) :
    ∃ z, holds M.rows z ∧ IsLeast (realCosts M) ((M.minimize.eval z):ℝ) := by
  let l := M.rows
  let r (i : Fin l.length) := l.get i
  let supp i := (r i).left.termsOn ∪ (r i).right.termsOn
  let W := M.minimize.termsOn ∪ univ.biUnion supp
  let f (i : Fin l.length) (x : Id E D → ℝ) := (r i).left.real x - (r i).right.real x
  have ha (i : Fin l.length) : Allowed W (f i) := by
    have hs : supp i ⊆ W := (subset_biUnion_of_mem supp (mem_univ i)).trans subset_union_right
    exact ((r i).left.allowed.more (subset_union_left.trans hs)).sub
      ((r i).right.allowed.more (subset_union_right.trans hs))
  have iff (x : Id E D → ℝ) : (∀ i, f i x ≤ 0) ↔ RealHolds M.rows x := by
    constructor
    · intro ht row hr
      obtain ⟨i,he⟩ := List.mem_iff_get.mp hr
      rw [← he]
      exact sub_nonpos.mp (ht i)
    exact fun ht i => sub_nonpos.mpr (ht _ (List.get_mem _ i))
  obtain ⟨_,z,hz,rfl⟩ := h
  obtain ⟨v,hv,hp⟩ := least f ha (M.minimize.allowed.more subset_union_left)
    (fun z hz => h0 _ ⟨z,(iff z).mp hz,rfl⟩) ⟨z,(iff z).mpr hz⟩
  have hvq : holds M.rows v := by
    intro row hr
    have h1 := (iff _).mp hv row hr
    rw [Form.coerce,Form.coerce] at h1
    exact Rat.cast_le.mp h1
  refine ⟨v,hvq,real_insert (show M.minimize.eval v ∈ ValuesOf M from ⟨v,hvq,rfl⟩),?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [← Form.coerce]
  exact hp _ ((iff _).mpr hy)

end
end R67.Matrix
