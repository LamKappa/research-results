import RP.SF165.Rate.Part105
import RP.SF165.Rate.Part106
import RP.SF165.Rate.Part107
import RP.SF165.Rate.Part108
import RP.SF165.Rate.Part109
import RP.SF165.Rate.Part110
import RP.SF165.Rate.Part111
import RP.SF165.Rate.Part112
import RP.SF165.Rate.Part113
import RP.SF165.Rate.Part114

namespace R65.Rate.Tables
set_option maxHeartbeats 1000000

def bisection1_1_0 : Checked .priority (tri ⟨grid 416821542912000,grid 125829120000000⟩ ⟨grid 389033440051200,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .yz part105 part106 (by decide +kernel)

def bisection1_1_1 : Checked .priority (tri ⟨grid 389033440051200,grid 117440512000000⟩ ⟨grid 389033440051200,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz bisection1_1_0 part107 (by decide +kernel)

def bisection1_1_2 : Checked .priority (tri ⟨grid 389033440051200,grid 117440512000000⟩ ⟨grid 333457234329600,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .yz bisection1_1_1 part108 (by decide +kernel)

def bisection1_1_3 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 333457234329600,grid 134217728000000⟩ ⟨grid 389033440051200,grid 117440512000000⟩) :=
  Checked.join .xz part109 part110 (by decide +kernel)

def bisection1_1_4 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 333457234329600,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz bisection1_1_2 bisection1_1_3 (by decide +kernel)

def bisection1_1_5 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 222304822886400,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .yz bisection1_1_4 part111 (by decide +kernel)

def bisection1_1_6 : Checked .priority (tri ⟨grid 222304822886400,grid 67108864000000⟩ ⟨grid 222304822886400,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz bisection1_1_5 part112 (by decide +kernel)

def bisection1_1_7 : Checked .priority (tri ⟨grid 222304822886400,grid 67108864000000⟩ ⟨0,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .yz bisection1_1_6 part113 (by decide +kernel)

def bisection1_1_8 : Checked .priority (tri ⟨0,0⟩ ⟨0,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz bisection1_1_7 part114 (by decide +kernel)

def root1_1 : Checked .priority (tri ⟨0,0⟩ ⟨0,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) := bisection1_1_8

end R65.Rate.Tables
