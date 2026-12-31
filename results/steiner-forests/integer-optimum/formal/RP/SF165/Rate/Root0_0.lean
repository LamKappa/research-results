import RP.SF165.Rate.Part000
import RP.SF165.Rate.Part001
import RP.SF165.Rate.Part002
import RP.SF165.Rate.Part003
import RP.SF165.Rate.Part004
import RP.SF165.Rate.Part005
import RP.SF165.Rate.Part006
import RP.SF165.Rate.Part007
import RP.SF165.Rate.Part008
import RP.SF165.Rate.Part009
import RP.SF165.Rate.Part010
import RP.SF165.Rate.Part011
import RP.SF165.Rate.Part012
import RP.SF165.Rate.Part013
import RP.SF165.Rate.Part014
import RP.SF165.Rate.Part015
import RP.SF165.Rate.Part016
import RP.SF165.Rate.Part017
import RP.SF165.Rate.Part018
import RP.SF165.Rate.Part019
import RP.SF165.Rate.Part020
import RP.SF165.Rate.Part021
import RP.SF165.Rate.Part022
import RP.SF165.Rate.Part023
import RP.SF165.Rate.Part024
import RP.SF165.Rate.Part025
import RP.SF165.Rate.Part026
import RP.SF165.Rate.Part027
import RP.SF165.Rate.Part028
import RP.SF165.Rate.Part029

namespace R65.Rate.Tables
set_option maxHeartbeats 1000000

def bisection0_0_0 : Checked .ordinary (tri ⟨grid 430715594342400,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .line part0 part1 (by decide +kernel)

def bisection0_0_1 : Checked .ordinary (tri ⟨grid 427242081484800,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩) :=
  Checked.join .line part2 part3 (by decide +kernel)

def bisection0_0_2 : Checked .ordinary (tri ⟨grid 423768568627200,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_1 part4 (by decide +kernel)

def bisection0_0_3 : Checked .ordinary (tri ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 420295055769600,grid 268435456000000⟩ ⟨grid 420295055769600,grid 268435456000000⟩) :=
  Checked.join .line part6 part7 (by decide +kernel)

def bisection0_0_4 : Checked .ordinary (tri ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 423768568627200,grid 268435456000000⟩ ⟨grid 423768568627200,grid 268435456000000⟩) :=
  Checked.join .line part5 bisection0_0_3 (by decide +kernel)

def bisection0_0_5 : Checked .ordinary (tri ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_2 bisection0_0_4 (by decide +kernel)

def bisection0_0_6 : Checked .ordinary (tri ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_0 bisection0_0_5 (by decide +kernel)

def bisection0_0_7 : Checked .ordinary (tri ⟨grid 413348030054400,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .line part8 part9 (by decide +kernel)

def bisection0_0_8 : Checked .ordinary (tri ⟨grid 409874517196800,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_7 part10 (by decide +kernel)

def bisection0_0_9 : Checked .ordinary (tri ⟨grid 402927491481600,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_8 part11 (by decide +kernel)

def bisection0_0_10 : Checked .ordinary (tri ⟨grid 389033440051200,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_9 part12 (by decide +kernel)

def bisection0_0_11 : Checked .ordinary (tri ⟨grid 389033440051200,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_6 bisection0_0_10 (by decide +kernel)

def bisection0_0_12 : Checked .ordinary (tri ⟨grid 333457234329600,grid 268435456000000⟩ ⟨grid 389033440051200,grid 268435456000000⟩ ⟨grid 389033440051200,grid 268435456000000⟩) :=
  Checked.join .line part13 part14 (by decide +kernel)

def bisection0_0_13 : Checked .ordinary (tri ⟨grid 333457234329600,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_11 bisection0_0_12 (by decide +kernel)

def bisection0_0_14 : Checked .ordinary (tri ⟨grid 305669131468800,grid 268435456000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩) :=
  Checked.join .line part15 part16 (by decide +kernel)

def bisection0_0_15 : Checked .ordinary (tri ⟨grid 277881028608000,grid 268435456000000⟩ ⟨grid 305669131468800,grid 268435456000000⟩ ⟨grid 305669131468800,grid 268435456000000⟩) :=
  Checked.join .line part17 part18 (by decide +kernel)

def bisection0_0_16 : Checked .ordinary (tri ⟨grid 277881028608000,grid 268435456000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_14 bisection0_0_15 (by decide +kernel)

def bisection0_0_17 : Checked .ordinary (tri ⟨grid 250092925747200,grid 268435456000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩) :=
  Checked.join .line part19 part20 (by decide +kernel)

def bisection0_0_18 : Checked .ordinary (tri ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 250092925747200,grid 268435456000000⟩ ⟨grid 250092925747200,grid 268435456000000⟩) :=
  Checked.join .line part21 part22 (by decide +kernel)

def bisection0_0_19 : Checked .ordinary (tri ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_17 bisection0_0_18 (by decide +kernel)

def bisection0_0_20 : Checked .ordinary (tri ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_16 bisection0_0_19 (by decide +kernel)

def bisection0_0_21 : Checked .ordinary (tri ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_13 bisection0_0_20 (by decide +kernel)

def bisection0_0_22 : Checked .ordinary (tri ⟨grid 194516720025600,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .line part23 part24 (by decide +kernel)

def bisection0_0_23 : Checked .ordinary (tri ⟨grid 166728617164800,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_22 part25 (by decide +kernel)

def bisection0_0_24 : Checked .ordinary (tri ⟨grid 111152411443200,grid 268435456000000⟩ ⟨grid 166728617164800,grid 268435456000000⟩ ⟨grid 166728617164800,grid 268435456000000⟩) :=
  Checked.join .line part26 part27 (by decide +kernel)

def bisection0_0_25 : Checked .ordinary (tri ⟨grid 111152411443200,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_23 bisection0_0_24 (by decide +kernel)

def bisection0_0_26 : Checked .ordinary (tri ⟨0,grid 268435456000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩) :=
  Checked.join .line part28 part29 (by decide +kernel)

def bisection0_0_27 : Checked .ordinary (tri ⟨0,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_25 bisection0_0_26 (by decide +kernel)

def bisection0_0_28 : Checked .ordinary (tri ⟨0,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .line bisection0_0_21 bisection0_0_27 (by decide +kernel)

def root0_0 : Checked .ordinary (tri ⟨0,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) := bisection0_0_28

end R65.Rate.Tables
