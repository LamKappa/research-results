import BOne.CellSmall
import BOne.CellRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

theorem Small.complete (q : Small ℚ) : ThreeList ∧ SingleList ∧ NativeSingle :=
  Comparison.complete (q.comparison (flat ℚ))

end BOne.Cell
