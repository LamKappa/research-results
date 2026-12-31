import BOne.GridQuantifiers
import BOne.GridArity
import BOne.Closed

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 16384
namespace BOne.Verified
open Word3

/-! Standalone form of B1 §2, equation (1). The input is the raw
color and weight tape, including all positions even at zero weight. -/

theorem grid : GridLemma.General := GridLemma.general acute

theorem grid_exists :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ m : ℕ, 0 < m ∧ GridLemma.Solves p m :=
  GridLemma.realized grid

end BOne.Verified
