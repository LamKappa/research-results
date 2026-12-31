import BOne.CellExclude
import BOne.FamilyRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

theorem Curvature.complete (q : Curvature) : ThreeList ∧ SingleList ∧ NativeSingle :=
  Exclusion.complete (Curvature.exclude q)

end BOne.Cell
