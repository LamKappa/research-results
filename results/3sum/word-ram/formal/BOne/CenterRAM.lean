import BOne.StarPrice
import BOne.AcuteRAM
noncomputable section
namespace BOne

theorem CenterBound.complete (h : CenterBound ℚ) :
    ThreeList ∧ SingleList ∧ NativeSingle :=
  h.acute.complete

end BOne
