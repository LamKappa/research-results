import RP.SF165.Sale.Compression
/- Adapted from RP/SF167/UniformBound.lean for the C21 physical cap. SHA-256 478835c0cb30e02f92cc5c4a3df8c8e0ecd91fe4339532667daab664a0da1577. -/
namespace R65.Sale.Pack
open R67
noncomputable section
open Finset
open scoped Classical
variable {I E D : Type} [DecidableEq I] [Fintype I] [Fintype D]

omit [DecidableEq I] in
theorem error_sum {z : Table I} (hz : corner z) (a : I → Bid E D) (x : I → ℚ)
    {y w : Mask D → ℚ} (hw : ∀ σ, 0 ≤ w σ ∧ w σ ≤ y σ) :
    (∑ σ, w σ*Bid.fraction a x σ) -
      unit * (∑ t : Slot, ∑ i ∈ chosen z t, Bid.debitTo a w i) ≤
      eta/2*(∑ σ, y σ) + 1/(2*eta)*(∑ σ, y σ * risk a x σ z) := by
  rw [← depth_pay hz,←sum_sub_distrib,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro σ _
  rw [risk_end hz]
  exact refund_error (hw σ)

def estimateTerms (a : I → Bid E D) (c : I → ℚ) (y w : Mask D → ℚ) (A : Finset I) :=
  (∑ i ∈ A, (c i - r*Bid.debitTo a w i)) +
    r * (∑ i ∈ A, ∑ j ∈ A, Bid.collision a y i j)

theorem evaluation {z : Table I} (hz : corner z) (a : I → Bid E D)
    (x c : I → ℚ) {y w : Mask D → ℚ} (hw : ∀ σ, 0 ≤ w σ ∧ w σ ≤ y σ) :
    p * (∑ t : Slot, unit * estimateTerms a c y w (chosen z t)) ≤
      estimator a x c y z - J * (∑ σ, w σ*Bid.fraction a x σ) + J*eta/2*(∑ σ, y σ) := by
  have herr := error_sum hz a x hw
  have hs (t : Slot) : estimateTerms a c y w (chosen z t) =
      (∑ i, c i * z (t,i)) - r * (∑ i ∈ chosen z t, Bid.debitTo a w i) +
        r * (∑ i, ∑ j, Bid.collision a y i j * z (t,i) * z (t,j)) := by
    rw [estimateTerms,point_bill hz,point_conflict hz,sum_sub_distrib,← mul_sum]
  rw [← mul_sum, sum_congr rfl (fun t _ => hs t), sum_add_distrib,sum_sub_distrib,
      ← mul_sum,← mul_sum]
  unfold estimator goods interference
  have h0 := mul_le_mul_of_nonneg_left herr J_pos.le
  rw [show J/(2*eta) = J*(1/(2*eta)) by ring]
  rw [J_eq] at h0 ⊢
  simp only [div_eq_mul_inv] at h0 ⊢
  linarith only [h0]

theorem universal [QCode I] (a : I → Bid E D) (x c : I → ℚ) (y : Mask D → ℚ)
    (hm : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hv : ∀ σ, Bid.fraction a x σ ≤ massCap)
    (hy : ∀ σ, 0 ≤ y σ)
    (hC : (∑ i, ∑ j, x i*x j*Bid.collision a y i j) ≤ refundCap * massCap * ∑ i, x i*c i)
    (w : Mask D → ℚ) (hw : ∀ σ, 0 ≤ w σ ∧ w σ ≤ y σ) :
    let z := table a x c y
    p * (∑ t : Slot, unit * estimateTerms a c y w (chosen z t)) ≤
      p*(∑ i, x i*c i) - J*(∑ σ, w σ*Bid.fraction a x σ) +
        J/B₀*(refundCap*massCap*(∑ i, x i*c i)) + J*eta*(1+massCap)/2*(∑ σ,y σ) := by
  intro z
  have hs := start_bound a x c y hm hv hy hC
  obtain ⟨h1,h2⟩ := roundPublic_spec (public_multi a x c y) (init_cube hm)
  change estimator a x c y z ≤ _ at h1
  have he := evaluation (z:=z) h2 a x c hw
  linarith only [hs,h1,he]

end
end R65.Sale.Pack
