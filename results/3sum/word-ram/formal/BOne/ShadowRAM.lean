import BOne.PlanarLift
import BOne.LineRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 860000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Planar
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Line Filter WithLp

theorem Shadow.complete (h : Shadow ℚ) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  Lifted.complete (Shadow.lifted h)

end BOne.Planar
