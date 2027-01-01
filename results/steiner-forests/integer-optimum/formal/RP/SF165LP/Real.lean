import RP.SF165LP.RealProjection

/-!
The two rational minimizers in the real LPs, with the fee chain for
the same feasible output. The only algorithm-specific inputs are the
integer lift and the pointwise price inequality on rational projections.
-/
namespace R65.Journal
noncomputable section
open R67 R67.Net R67.Matrix Finset
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (a : R67.Front E D) (av : Finset E → ℚ) (es : List E) (n : ℕ)

theorem real_empty_assignments (hg : ¬g.possible) :
    ¬∃ z, RealHolds (matrix g a av es n).rows z := by
  rintro ⟨z,hz⟩
  have hc : (matrix g a av es n).minimize.real z ∈ realCosts (matrix g a av es n) :=
    ⟨z,hz,rfl⟩
  rw [real_empty g a av es n hg] at hc
  exact hc

theorem real_binary_point (hi : ∀ H, g.serves H → projection g a av es n (paidBits H))
    (X : E → ℝ) (hb : ∀ i, X i = 0 ∨ X i = 1) :
    (∃ z, realOriginal z = X ∧ RealHolds (matrix g a av es n).rows z) ↔
      g.serves (univ.filter (fun i => X i = 1)) := by
  let H := univ.filter (fun i => X i = 1)
  have he : (fun i => (paidBits H i:ℝ)) = X := by
    funext i
    rcases hb i with h|h <;> simp [H,paidBits,h]
  have hh := real_binary g a av es n hi H
  rw [he] at hh
  exact hh

theorem real_minimizer (hi : ∀ H, g.serves H → projection g a av es n (paidBits H))
    (hg : g.possible) :
    ∃ z, holds (matrix g a av es n).rows z ∧
      IsLeast (realCosts (matrix g a av es n)) (((matrix g a av es n).minimize.eval z):ℝ) :=
  R67.Matrix.minimum _ ((real_feasible g a av es n hi).mpr hg)
    (real_nonnegative g a av es n)

theorem optimal_value_in_matrix
    (hi : ∀ H, g.serves H → projection g a av es n (paidBits H)) (hg : g.possible) :
    (g.opt ∅:ℝ) ∈ realCosts (matrix g a av es n) := by
  obtain ⟨F,hF,he⟩ := g.optimal_minimal hg ∅
  have hs : g.serves F := by simpa [Net.completes] using hF.serves
  apply real_insert
  exact (matrix_cost g a av es n _).mpr ⟨_,hi F hs,(g.value_true F).trans he⟩

theorem real_optima {A : Finset E}
    (hi : ∀ H, g.serves H → projection g a av es n (paidBits H))
    (hA : g.serves A)
    (hPay : ∀ X, projection g a av es n X → g.bill A ≤ Cfg.r*g.value X) :
    ∃ (x : E → ℚ) (z : Values E D),
      g.Covers ∅ x ∧ (∀ i, x i ≤ 1) ∧ holds (matrix g a av es n).rows z ∧
      IsLeast (cutBox g) (g.value x:ℝ) ∧
      IsLeast (realCosts (matrix g a av es n)) (((matrix g a av es n).minimize.eval z):ℝ) ∧
      g.value x ≤ (matrix g a av es n).minimize.eval z ∧
      (matrix g a av es n).minimize.eval z ≤ g.opt ∅ ∧ g.opt ∅ ≤ g.bill A ∧
      g.bill A ≤ Cfg.r*(matrix g a av es n).minimize.eval z := by
  have hg := g.possible_iff.mpr ⟨A,hA⟩
  obtain ⟨x,hx,hu,hc,_⟩ := bounded_cut_min g hg
  obtain ⟨z,hz,hm⟩ := real_minimizer g a av es n hi hg
  have h1 := hc.2 (real_values_subset g a av es n hm.1)
  have h2 := hm.2 (optimal_value_in_matrix g a av es n hi hg)
  have h3 : g.opt ∅ ≤ g.bill A := g.opt_le (by simpa [Net.completes] using hA)
  have h4 := hPay (original z) ((matrix_spec g a av es n _).mpr ⟨z,rfl,hz⟩)
  rw [← matrix_eval g a av es n z] at h4
  exact ⟨x,z,hx,hu,hz,hc,hm,Rat.cast_le.mp h1,Rat.cast_le.mp h2,h3,h4⟩

end
end R65.Journal
