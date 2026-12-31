import BOne.CircleSharp
import BOne.SharpRAM

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! The outstanding claim now concerns only the boundary of the
stationary weights. In particular it does not assume any algorithm. -/
theorem Boundary.complete (b : Boundary ℚ) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  Radial.complete (Boundary.sharp b (Word3.prices ℚ))

end BOne.Circle
