import BOne.CellPositive

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! One analytic assertion left at this interface. Uniform separation
of the penalized suprema from zero on a right neighborhood is ruled
out by the subsequent variational comparison, when available. -/
def Small (K : Type) [Field K] :=
  ∀ δ : ℝ, 0 < δ → ¬ ∀ᶠ ε : ℝ in 𝓝[>] 0, (values K ε).Nonempty ∧ δ < peak K ε

theorem Small.comparison {K : Type} [Field K] (q : Small K) (fl : Flat K) :
    Comparison K := by
  apply Weak.comparison
  by_contra h
  obtain ⟨δ,hd,hu⟩ := positive fl h
  exact q δ hd hu

end BOne.Cell
