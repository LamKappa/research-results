import BOne.WordRAM
import BOne.GridAll
import BOne.TwoOrders

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 16384
namespace BOne.Verified
open Word3

/-! The two input layouts have independent, fully charged executions
of the same program. B1 equation (1) also has a standalone program. -/
theorem bothLayouts : SourceLayouts := source_layouts allTargets

theorem manuscript :
    OnThree ∧ OnSingle ∧ GridLemma.General ∧ SourceLayouts :=
  ⟨allTargets,distinctPartners,grid,bothLayouts⟩

end BOne.Verified
