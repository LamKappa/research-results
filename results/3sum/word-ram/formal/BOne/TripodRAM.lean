import BOne.CenterRAM
import BOne.ConeComparison
noncomputable section
namespace BOne

theorem Tripod.complete (h : Tripod ℚ) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  CenterBound.complete (Tripod.center h)

end BOne
