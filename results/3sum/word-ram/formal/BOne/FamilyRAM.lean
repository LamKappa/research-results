import BOne.CellFamily
import BOne.PositiveRAM
import BOne.GaussExact

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

theorem Exclusion.complete (q : Exclusion) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  Small.complete (Exclusion.small q (flat ℚ) Gauss.transform (Word3.prices ℚ))

end BOne.Cell
