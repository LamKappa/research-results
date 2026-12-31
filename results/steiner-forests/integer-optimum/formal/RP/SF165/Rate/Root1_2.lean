import RP.SF165.Rate.Part115
import RP.SF165.Rate.Part116
import RP.SF165.Rate.Part117
import RP.SF165.Rate.Part118
import RP.SF165.Rate.Part119
import RP.SF165.Rate.Part120
import RP.SF165.Rate.Part121
import RP.SF165.Rate.Part122
import RP.SF165.Rate.Part123
import RP.SF165.Rate.Part124
import RP.SF165.Rate.Part125
import RP.SF165.Rate.Part126
import RP.SF165.Rate.Part127
import RP.SF165.Rate.Part128
import RP.SF165.Rate.Part129
import RP.SF165.Rate.Part130
import RP.SF165.Rate.Part131
import RP.SF165.Rate.Part132
import RP.SF165.Rate.Part133
import RP.SF165.Rate.Part134
import RP.SF165.Rate.Part135
import RP.SF165.Rate.Part136
import RP.SF165.Rate.Part137
import RP.SF165.Rate.Part138
import RP.SF165.Rate.Part139
import RP.SF165.Rate.Part140
import RP.SF165.Rate.Part141
import RP.SF165.Rate.Part142
import RP.SF165.Rate.Part143
import RP.SF165.Rate.Part144
import RP.SF165.Rate.Part145
import RP.SF165.Rate.Part146
import RP.SF165.Rate.Part147
import RP.SF165.Rate.Part148
import RP.SF165.Rate.Part149
import RP.SF165.Rate.Part150
import RP.SF165.Rate.Part151
import RP.SF165.Rate.Part152
import RP.SF165.Rate.Part153
import RP.SF165.Rate.Part154
import RP.SF165.Rate.Part155
import RP.SF165.Rate.Part156
import RP.SF165.Rate.Part157

namespace R65.Rate.Tables
set_option maxHeartbeats 1000000

def bisection1_2_0 : Checked .priority (tri ⟨grid 416821542912000,grid 243269632000000⟩ ⟨grid 444609645772800,grid 234881024000000⟩ ⟨grid 430715594342400,grid 255852544000000⟩) :=
  Checked.join .xy part116 part117 (by decide +kernel)

def bisection1_2_1 : Checked .priority (tri ⟨grid 416821542912000,grid 243269632000000⟩ ⟨grid 444609645772800,grid 234881024000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz part115 bisection1_2_0 (by decide +kernel)

def bisection1_2_2 : Checked .priority (tri ⟨grid 416821542912000,grid 243269632000000⟩ ⟨grid 430715594342400,grid 222298112000000⟩ ⟨grid 444609645772800,grid 234881024000000⟩) :=
  Checked.join .xz part119 part120 (by decide +kernel)

def bisection1_2_3 : Checked .priority (tri ⟨grid 416821542912000,grid 243269632000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩ ⟨grid 444609645772800,grid 234881024000000⟩) :=
  Checked.join .xy part118 bisection1_2_2 (by decide +kernel)

def bisection1_2_4 : Checked .priority (tri ⟨grid 416821542912000,grid 243269632000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_2_1 bisection1_2_3 (by decide +kernel)

def bisection1_2_5 : Checked .priority (tri ⟨grid 416821542912000,grid 209715200000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩ ⟨grid 430715594342400,grid 222298112000000⟩) :=
  Checked.join .xy part122 part123 (by decide +kernel)

def bisection1_2_6 : Checked .priority (tri ⟨grid 416821542912000,grid 209715200000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩ ⟨grid 416821542912000,grid 243269632000000⟩) :=
  Checked.join .yz part121 bisection1_2_5 (by decide +kernel)

def bisection1_2_7 : Checked .priority (tri ⟨grid 389033440051200,grid 218103808000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩ ⟨grid 416821542912000,grid 243269632000000⟩) :=
  Checked.join .xy bisection1_2_6 part124 (by decide +kernel)

def bisection1_2_8 : Checked .priority (tri ⟨grid 389033440051200,grid 218103808000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_2_4 bisection1_2_7 (by decide +kernel)

def bisection1_2_9 : Checked .priority (tri ⟨grid 416821542912000,grid 176160768000000⟩ ⟨grid 444609645772800,grid 167772160000000⟩ ⟨grid 430715594342400,grid 188743680000000⟩) :=
  Checked.join .xy part126 part127 (by decide +kernel)

def bisection1_2_10 : Checked .priority (tri ⟨grid 416821542912000,grid 176160768000000⟩ ⟨grid 444609645772800,grid 167772160000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩) :=
  Checked.join .xz part125 bisection1_2_9 (by decide +kernel)

def bisection1_2_11 : Checked .priority (tri ⟨grid 416821542912000,grid 176160768000000⟩ ⟨grid 430715594342400,grid 155189248000000⟩ ⟨grid 444609645772800,grid 167772160000000⟩) :=
  Checked.join .xz part129 part130 (by decide +kernel)

def bisection1_2_12 : Checked .priority (tri ⟨grid 416821542912000,grid 176160768000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 167772160000000⟩) :=
  Checked.join .xy part128 bisection1_2_11 (by decide +kernel)

def bisection1_2_13 : Checked .priority (tri ⟨grid 416821542912000,grid 176160768000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩) :=
  Checked.join .yz bisection1_2_10 bisection1_2_12 (by decide +kernel)

def bisection1_2_14 : Checked .priority (tri ⟨grid 416821542912000,grid 209715200000000⟩ ⟨grid 430715594342400,grid 188743680000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩) :=
  Checked.join .xz part131 part132 (by decide +kernel)

def bisection1_2_15 : Checked .priority (tri ⟨grid 416821542912000,grid 209715200000000⟩ ⟨grid 416821542912000,grid 176160768000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩) :=
  Checked.join .yz bisection1_2_14 part133 (by decide +kernel)

def bisection1_2_16 : Checked .priority (tri ⟨grid 389033440051200,grid 218103808000000⟩ ⟨grid 416821542912000,grid 176160768000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩) :=
  Checked.join .xz bisection1_2_15 part134 (by decide +kernel)

def bisection1_2_17 : Checked .priority (tri ⟨grid 389033440051200,grid 218103808000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 201326592000000⟩) :=
  Checked.join .xy bisection1_2_13 bisection1_2_16 (by decide +kernel)

def bisection1_2_18 : Checked .priority (tri ⟨grid 389033440051200,grid 218103808000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_2_8 bisection1_2_17 (by decide +kernel)

def bisection1_2_19 : Checked .priority (tri ⟨grid 389033440051200,grid 150994944000000⟩ ⟨grid 416821542912000,grid 176160768000000⟩ ⟨grid 389033440051200,grid 218103808000000⟩) :=
  Checked.join .xz part135 part136 (by decide +kernel)

def bisection1_2_20 : Checked .priority (tri ⟨grid 389033440051200,grid 150994944000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 416821542912000,grid 176160768000000⟩) :=
  Checked.join .xy part137 part138 (by decide +kernel)

def bisection1_2_21 : Checked .priority (tri ⟨grid 389033440051200,grid 150994944000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 389033440051200,grid 218103808000000⟩) :=
  Checked.join .yz bisection1_2_19 bisection1_2_20 (by decide +kernel)

def bisection1_2_22 : Checked .priority (tri ⟨grid 333457234329600,grid 167772160000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 389033440051200,grid 218103808000000⟩) :=
  Checked.join .xy bisection1_2_21 part139 (by decide +kernel)

def bisection1_2_23 : Checked .priority (tri ⟨grid 333457234329600,grid 167772160000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_2_18 bisection1_2_22 (by decide +kernel)

def bisection1_2_24 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 423768568627200,grid 257949696000000⟩ ⟨grid 430715594342400,grid 264241152000000⟩) :=
  Checked.join .xz part142 part143 (by decide +kernel)

def bisection1_2_25 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 430715594342400,grid 255852544000000⟩ ⟨grid 430715594342400,grid 264241152000000⟩) :=
  Checked.join .xy part141 bisection1_2_24 (by decide +kernel)

def bisection1_2_26 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 430715594342400,grid 255852544000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz part140 bisection1_2_25 (by decide +kernel)

def bisection1_2_27 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 416821542912000,grid 243269632000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_2_26 part144 (by decide +kernel)

def bisection1_2_28 : Checked .priority (tri ⟨grid 389033440051200,grid 251658240000000⟩ ⟨grid 416821542912000,grid 243269632000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_2_27 part145 (by decide +kernel)

def bisection1_2_29 : Checked .priority (tri ⟨grid 389033440051200,grid 251658240000000⟩ ⟨grid 389033440051200,grid 218103808000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_2_28 part146 (by decide +kernel)

def bisection1_2_30 : Checked .priority (tri ⟨grid 333457234329600,grid 234881024000000⟩ ⟨grid 389033440051200,grid 218103808000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_2_29 part147 (by decide +kernel)

def bisection1_2_31 : Checked .priority (tri ⟨grid 333457234329600,grid 234881024000000⟩ ⟨grid 333457234329600,grid 167772160000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_2_30 part148 (by decide +kernel)

def bisection1_2_32 : Checked .priority (tri ⟨grid 222304822886400,grid 201326592000000⟩ ⟨grid 333457234329600,grid 167772160000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_2_31 part149 (by decide +kernel)

def bisection1_2_33 : Checked .priority (tri ⟨grid 222304822886400,grid 201326592000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_2_23 bisection1_2_32 (by decide +kernel)

def bisection1_2_34 : Checked .priority (tri ⟨grid 389033440051200,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 416821542912000,grid 142606336000000⟩) :=
  Checked.join .xy part153 part154 (by decide +kernel)

def bisection1_2_35 : Checked .priority (tri ⟨grid 389033440051200,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 389033440051200,grid 150994944000000⟩) :=
  Checked.join .yz part152 bisection1_2_34 (by decide +kernel)

def bisection1_2_36 : Checked .priority (tri ⟨grid 333457234329600,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 389033440051200,grid 150994944000000⟩) :=
  Checked.join .xy bisection1_2_35 part155 (by decide +kernel)

def bisection1_2_37 : Checked .priority (tri ⟨grid 333457234329600,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 333457234329600,grid 167772160000000⟩) :=
  Checked.join .yz part151 bisection1_2_36 (by decide +kernel)

def bisection1_2_38 : Checked .priority (tri ⟨grid 222304822886400,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 333457234329600,grid 167772160000000⟩) :=
  Checked.join .xy bisection1_2_37 part156 (by decide +kernel)

def bisection1_2_39 : Checked .priority (tri ⟨grid 222304822886400,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 222304822886400,grid 201326592000000⟩) :=
  Checked.join .yz part150 bisection1_2_38 (by decide +kernel)

def bisection1_2_40 : Checked .priority (tri ⟨0,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 222304822886400,grid 201326592000000⟩) :=
  Checked.join .xy bisection1_2_39 part157 (by decide +kernel)

def bisection1_2_41 : Checked .priority (tri ⟨0,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_2_33 bisection1_2_40 (by decide +kernel)

def root1_2 : Checked .priority (tri ⟨0,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) := bisection1_2_41

end R65.Rate.Tables
