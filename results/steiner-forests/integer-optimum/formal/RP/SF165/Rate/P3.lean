import RP.SF165.Rate.Frame
import RP.SF165.Rate.Root0_0
import RP.SF165.Rate.Root1_0
import RP.SF165.Rate.Root1_1
import RP.SF165.Rate.Root1_2
import RP.SF165.Rate.Root1_3
import RP.SF165.Rate.Root2_0
import RP.SF165.Rate.Root3_0
import RP.SF165.Rate.Root4_0
import RP.SF165.Rate.Root4_1
import RP.SF165.Rate.Root4_2
import RP.SF165.Rate.Root4_3
import RP.SF165.Rate.Root5_0
import RP.SF165.Rate.Root5_1

/-! The complete C21 p3 table. -/
namespace R65.Rate

def p3 : Atlas := Frame.toAtlas
  ⟨Tables.root0_0,
   Tables.root1_0,
   Tables.root1_1,
   Tables.root1_2,
   Tables.root1_3,
   Tables.root2_0,
   Tables.root3_0,
   Tables.root4_0,
   Tables.root4_1,
   Tables.root4_2,
   Tables.root4_3,
   Tables.root5_0,
   Tables.root5_1⟩

end R65.Rate
