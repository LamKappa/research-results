import BOne.ConeLaw
import BOne.MedianDisk
import BOne.MedianStationary

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! A cone with a common homogeneous price and a proved finite-list
gain law. The geometry of a stationary triple is a separate question. -/
structure Model (K X : Type) [Field K] [MetricSpace X] where
  T : ConeData X
  cat : CATZero X
  A : Prices.Atlas K X
  hom : Homogeneous T A
  disc : Disciplined A
  gains : Gains T A

def Sharp (K : Type) [Field K] : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompleteSpace X] (M : Model K X),
  ∀ x y z : X, M.T.normSq x = 1 → M.T.normSq y = 1 → M.T.normSq z = 1 →
  ∀ a b : ℝ, 0 < b → b ≤ a → a^2 < 2*b^2 → Median.stationary M.T a b b x y z →
  ∀ r s t : ℝ, 0 < r → 0 < s → 0 < t →
    Median.half a b r s t ≤ Diagonal.cost M.A
      {M.T.vertex,M.T.scale r x,M.T.scale s y,M.T.scale t z}

end BOne.Radial
