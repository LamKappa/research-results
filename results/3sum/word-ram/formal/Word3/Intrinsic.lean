import Word3.Mask
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! All diagonal prices on one finite array of sites, including repeated
marks, come from the very same normalized point. -/
noncomputable section
namespace Word3.Diagonal
open OAI.LinearAlgebra
open MatrixExponent
open SpectralBooks SpectralBooks.SiteTensor
open scoped Classical NNReal
variable {F X : Type} [Field F] [MetricSpace X]
variable (A : Prices.Atlas F X) {I : Type} [Fintype I] [Nontrivial I]

theorem point (v : I → X) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop),
    ∃ d : ℝ, 0 ≤ d ∧ ∀ S : Finset I, S.Nonempty →
      cost A (S.image v) = d * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal F S (Fin 2))) : ℝ) := by
  obtain ⟨d,f,hd,hf,e⟩ := ordinary A v
  refine ⟨Transfer.pullPoint f hf, d, hd, ?_⟩
  intro S hs
  rw [shared A hs, e]
  have eq : ((Transfer.pullPoint f hf).val (ofRaw (Raw.maskDiagonal F S (Fin 2))) : ℝ) =
      f (Spectral.Tensor.shared F S 2) := by
    exact congrArg f (Transfer.trMask F S (show 0 < 2 by decide))
  rw [eq]
  rfl

theorem point_map (v : I ↪ X) :
    ∃ φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I F → _ → Prop),
    ∃ d : ℝ, 0 ≤ d ∧ ∀ S : Finset I, S.Nonempty →
      cost A (S.map v) = d * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal F S (Fin 2))) : ℝ) := by
  obtain ⟨f,d,hd,h⟩ := point A (v : I → X)
  exact ⟨f,d,hd,fun S hs => by rw [Finset.map_eq_image]; exact h S hs⟩

end Word3.Diagonal
