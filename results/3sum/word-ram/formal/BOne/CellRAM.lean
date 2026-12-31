import BOne.CellShadow
import BOne.CellFlat
import BOne.ShadowRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

theorem Comparison.complete (p : Comparison ℚ) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  Planar.Shadow.complete (Comparison.shadow p (flat ℚ))

end BOne.Cell
