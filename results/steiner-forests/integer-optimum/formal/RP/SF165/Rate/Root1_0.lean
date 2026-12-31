import RP.SF165.Rate.Part030
import RP.SF165.Rate.Part031
import RP.SF165.Rate.Part032
import RP.SF165.Rate.Part033
import RP.SF165.Rate.Part034
import RP.SF165.Rate.Part035
import RP.SF165.Rate.Part036
import RP.SF165.Rate.Part037
import RP.SF165.Rate.Part038
import RP.SF165.Rate.Part039
import RP.SF165.Rate.Part040
import RP.SF165.Rate.Part041
import RP.SF165.Rate.Part042
import RP.SF165.Rate.Part043
import RP.SF165.Rate.Part044
import RP.SF165.Rate.Part045
import RP.SF165.Rate.Part046
import RP.SF165.Rate.Part047
import RP.SF165.Rate.Part048
import RP.SF165.Rate.Part049
import RP.SF165.Rate.Part050
import RP.SF165.Rate.Part051
import RP.SF165.Rate.Part052
import RP.SF165.Rate.Part053
import RP.SF165.Rate.Part054
import RP.SF165.Rate.Part055
import RP.SF165.Rate.Part056
import RP.SF165.Rate.Part057
import RP.SF165.Rate.Part058
import RP.SF165.Rate.Part059
import RP.SF165.Rate.Part060
import RP.SF165.Rate.Part061
import RP.SF165.Rate.Part062
import RP.SF165.Rate.Part063
import RP.SF165.Rate.Part064
import RP.SF165.Rate.Part065
import RP.SF165.Rate.Part066
import RP.SF165.Rate.Part067
import RP.SF165.Rate.Part068
import RP.SF165.Rate.Part069
import RP.SF165.Rate.Part070
import RP.SF165.Rate.Part071
import RP.SF165.Rate.Part072
import RP.SF165.Rate.Part073
import RP.SF165.Rate.Part074
import RP.SF165.Rate.Part075
import RP.SF165.Rate.Part076
import RP.SF165.Rate.Part077
import RP.SF165.Rate.Part078
import RP.SF165.Rate.Part079
import RP.SF165.Rate.Part080
import RP.SF165.Rate.Part081
import RP.SF165.Rate.Part082
import RP.SF165.Rate.Part083
import RP.SF165.Rate.Part084
import RP.SF165.Rate.Part085
import RP.SF165.Rate.Part086
import RP.SF165.Rate.Part087
import RP.SF165.Rate.Part088
import RP.SF165.Rate.Part089
import RP.SF165.Rate.Part090
import RP.SF165.Rate.Part091
import RP.SF165.Rate.Part092
import RP.SF165.Rate.Part093
import RP.SF165.Rate.Part094
import RP.SF165.Rate.Part095
import RP.SF165.Rate.Part096
import RP.SF165.Rate.Part097
import RP.SF165.Rate.Part098
import RP.SF165.Rate.Part099
import RP.SF165.Rate.Part100
import RP.SF165.Rate.Part101
import RP.SF165.Rate.Part102
import RP.SF165.Rate.Part103
import RP.SF165.Rate.Part104

namespace R65.Rate.Tables
set_option maxHeartbeats 1000000

def bisection1_0_0 : Checked .priority (tri ⟨grid 389033440051200,grid 83886080000000⟩ ⟨grid 444609645772800,grid 67108864000000⟩ ⟨grid 416821542912000,grid 109051904000000⟩) :=
  Checked.join .xy part31 part32 (by decide +kernel)

def bisection1_0_1 : Checked .priority (tri ⟨grid 389033440051200,grid 83886080000000⟩ ⟨grid 444609645772800,grid 67108864000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz part30 bisection1_0_0 (by decide +kernel)

def bisection1_0_2 : Checked .priority (tri ⟨grid 389033440051200,grid 83886080000000⟩ ⟨grid 416821542912000,grid 41943040000000⟩ ⟨grid 444609645772800,grid 67108864000000⟩) :=
  Checked.join .xz part34 part35 (by decide +kernel)

def bisection1_0_3 : Checked .priority (tri ⟨grid 389033440051200,grid 83886080000000⟩ ⟨grid 444609645772800,0⟩ ⟨grid 444609645772800,grid 67108864000000⟩) :=
  Checked.join .xy part33 bisection1_0_2 (by decide +kernel)

def bisection1_0_4 : Checked .priority (tri ⟨grid 389033440051200,grid 83886080000000⟩ ⟨grid 444609645772800,0⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .yz bisection1_0_1 bisection1_0_3 (by decide +kernel)

def bisection1_0_5 : Checked .priority (tri ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 416821542912000,grid 41943040000000⟩ ⟨grid 389033440051200,grid 50331648000000⟩) :=
  Checked.join .xy part37 part38 (by decide +kernel)

def bisection1_0_6 : Checked .priority (tri ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 416821542912000,grid 41943040000000⟩ ⟨grid 389033440051200,grid 83886080000000⟩) :=
  Checked.join .xz part36 bisection1_0_5 (by decide +kernel)

def bisection1_0_7 : Checked .priority (tri ⟨grid 416821542912000,grid 8388608000000⟩ ⟨grid 444609645772800,0⟩ ⟨grid 430715594342400,grid 20971520000000⟩) :=
  Checked.join .xy part40 part41 (by decide +kernel)

def bisection1_0_8 : Checked .priority (tri ⟨grid 416821542912000,grid 8388608000000⟩ ⟨grid 444609645772800,0⟩ ⟨grid 416821542912000,grid 41943040000000⟩) :=
  Checked.join .yz part39 bisection1_0_7 (by decide +kernel)

def bisection1_0_9 : Checked .priority (tri ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 416821542912000,grid 8388608000000⟩ ⟨grid 416821542912000,grid 41943040000000⟩) :=
  Checked.join .xz part42 part43 (by decide +kernel)

def bisection1_0_10 : Checked .priority (tri ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 444609645772800,0⟩ ⟨grid 416821542912000,grid 41943040000000⟩) :=
  Checked.join .xy bisection1_0_8 bisection1_0_9 (by decide +kernel)

def bisection1_0_11 : Checked .priority (tri ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 444609645772800,0⟩ ⟨grid 389033440051200,grid 83886080000000⟩) :=
  Checked.join .yz bisection1_0_6 bisection1_0_10 (by decide +kernel)

def bisection1_0_12 : Checked .priority (tri ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 361245337190400,grid 25165824000000⟩ ⟨grid 361245337190400,grid 58720256000000⟩) :=
  Checked.join .xz part46 part47 (by decide +kernel)

def bisection1_0_13 : Checked .priority (tri ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 361245337190400,grid 58720256000000⟩) :=
  Checked.join .xy part45 bisection1_0_12 (by decide +kernel)

def bisection1_0_14 : Checked .priority (tri ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 389033440051200,grid 83886080000000⟩) :=
  Checked.join .xz part44 bisection1_0_13 (by decide +kernel)

def bisection1_0_15 : Checked .priority (tri ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 444609645772800,0⟩ ⟨grid 389033440051200,grid 83886080000000⟩) :=
  Checked.join .xy bisection1_0_11 bisection1_0_14 (by decide +kernel)

def bisection1_0_16 : Checked .priority (tri ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 444609645772800,0⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz bisection1_0_4 bisection1_0_15 (by decide +kernel)

def bisection1_0_17 : Checked .priority (tri ⟨grid 389033440051200,grid 117440512000000⟩ ⟨grid 416821542912000,grid 109051904000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz part48 part49 (by decide +kernel)

def bisection1_0_18 : Checked .priority (tri ⟨grid 389033440051200,grid 117440512000000⟩ ⟨grid 389033440051200,grid 83886080000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .yz bisection1_0_17 part50 (by decide +kernel)

def bisection1_0_19 : Checked .priority (tri ⟨grid 361245337190400,grid 92274688000000⟩ ⟨grid 389033440051200,grid 83886080000000⟩ ⟨grid 389033440051200,grid 117440512000000⟩) :=
  Checked.join .xz part51 part52 (by decide +kernel)

def bisection1_0_20 : Checked .priority (tri ⟨grid 361245337190400,grid 109051904000000⟩ ⟨grid 361245337190400,grid 92274688000000⟩ ⟨grid 389033440051200,grid 117440512000000⟩) :=
  Checked.join .yz part53 part54 (by decide +kernel)

def bisection1_0_21 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 361245337190400,grid 92274688000000⟩ ⟨grid 389033440051200,grid 117440512000000⟩) :=
  Checked.join .xz bisection1_0_20 part55 (by decide +kernel)

def bisection1_0_22 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 389033440051200,grid 83886080000000⟩ ⟨grid 389033440051200,grid 117440512000000⟩) :=
  Checked.join .xy bisection1_0_19 bisection1_0_21 (by decide +kernel)

def bisection1_0_23 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 389033440051200,grid 83886080000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz bisection1_0_18 bisection1_0_22 (by decide +kernel)

def bisection1_0_24 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 361245337190400,grid 58720256000000⟩ ⟨grid 389033440051200,grid 83886080000000⟩) :=
  Checked.join .xz part56 part57 (by decide +kernel)

def bisection1_0_25 : Checked .priority (tri ⟨grid 333457234329600,grid 67108864000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 347351285760000,grid 46137344000000⟩) :=
  Checked.join .xy part59 part60 (by decide +kernel)

def bisection1_0_26 : Checked .priority (tri ⟨grid 333457234329600,grid 67108864000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 361245337190400,grid 58720256000000⟩) :=
  Checked.join .yz part58 bisection1_0_25 (by decide +kernel)

def bisection1_0_27 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 361245337190400,grid 58720256000000⟩) :=
  Checked.join .xy bisection1_0_26 part61 (by decide +kernel)

def bisection1_0_28 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 389033440051200,grid 83886080000000⟩) :=
  Checked.join .yz bisection1_0_24 bisection1_0_27 (by decide +kernel)

def bisection1_0_29 : Checked .priority (tri ⟨grid 333457234329600,grid 100663296000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .yz bisection1_0_23 bisection1_0_28 (by decide +kernel)

def bisection1_0_30 : Checked .priority (tri ⟨grid 319563182899200,grid 54525952000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 333457234329600,grid 67108864000000⟩) :=
  Checked.join .yz part63 part64 (by decide +kernel)

def bisection1_0_31 : Checked .priority (tri ⟨grid 305669131468800,grid 75497472000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 333457234329600,grid 67108864000000⟩) :=
  Checked.join .xy bisection1_0_30 part65 (by decide +kernel)

def bisection1_0_32 : Checked .priority (tri ⟨grid 305669131468800,grid 75497472000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 333457234329600,grid 100663296000000⟩) :=
  Checked.join .yz part62 bisection1_0_31 (by decide +kernel)

def bisection1_0_33 : Checked .priority (tri ⟨grid 305669131468800,grid 41943040000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 319563182899200,grid 54525952000000⟩) :=
  Checked.join .xy part67 part68 (by decide +kernel)

def bisection1_0_34 : Checked .priority (tri ⟨grid 305669131468800,grid 41943040000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 305669131468800,grid 75497472000000⟩) :=
  Checked.join .yz part66 bisection1_0_33 (by decide +kernel)

def bisection1_0_35 : Checked .priority (tri ⟨grid 277881028608000,grid 50331648000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 305669131468800,grid 75497472000000⟩) :=
  Checked.join .xy bisection1_0_34 part69 (by decide +kernel)

def bisection1_0_36 : Checked .priority (tri ⟨grid 277881028608000,grid 50331648000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 333457234329600,grid 100663296000000⟩) :=
  Checked.join .xz bisection1_0_32 bisection1_0_35 (by decide +kernel)

def bisection1_0_37 : Checked .priority (tri ⟨grid 222304822886400,grid 67108864000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 333457234329600,grid 100663296000000⟩) :=
  Checked.join .xy bisection1_0_36 part70 (by decide +kernel)

def bisection1_0_38 : Checked .priority (tri ⟨grid 222304822886400,grid 67108864000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz bisection1_0_29 bisection1_0_37 (by decide +kernel)

def bisection1_0_39 : Checked .priority (tri ⟨grid 222304822886400,grid 67108864000000⟩ ⟨grid 444609645772800,0⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xy bisection1_0_16 bisection1_0_38 (by decide +kernel)

def bisection1_0_40 : Checked .priority (tri ⟨grid 305669131468800,grid 25165824000000⟩ ⟨grid 305669131468800,grid 41943040000000⟩ ⟨grid 298722105753600,grid 31457280000000⟩) :=
  Checked.join .xy part74 part75 (by decide +kernel)

def bisection1_0_41 : Checked .priority (tri ⟨grid 305669131468800,grid 25165824000000⟩ ⟨grid 305669131468800,grid 41943040000000⟩ ⟨grid 291775080038400,grid 37748736000000⟩) :=
  Checked.join .xz part73 bisection1_0_40 (by decide +kernel)

def bisection1_0_42 : Checked .priority (tri ⟨grid 305669131468800,grid 25165824000000⟩ ⟨grid 305669131468800,grid 41943040000000⟩ ⟨grid 277881028608000,grid 50331648000000⟩) :=
  Checked.join .xz part72 bisection1_0_41 (by decide +kernel)

def bisection1_0_43 : Checked .priority (tri ⟨grid 305669131468800,grid 25165824000000⟩ ⟨grid 312616157184000,grid 35651584000000⟩ ⟨grid 305669131468800,grid 41943040000000⟩) :=
  Checked.join .xz part77 part78 (by decide +kernel)

def bisection1_0_44 : Checked .priority (tri ⟨grid 305669131468800,grid 25165824000000⟩ ⟨grid 319563182899200,grid 29360128000000⟩ ⟨grid 305669131468800,grid 41943040000000⟩) :=
  Checked.join .yz bisection1_0_43 part79 (by decide +kernel)

def bisection1_0_45 : Checked .priority (tri ⟨grid 305669131468800,grid 25165824000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 305669131468800,grid 41943040000000⟩) :=
  Checked.join .xy part76 bisection1_0_44 (by decide +kernel)

def bisection1_0_46 : Checked .priority (tri ⟨grid 305669131468800,grid 25165824000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 277881028608000,grid 50331648000000⟩) :=
  Checked.join .yz bisection1_0_42 bisection1_0_45 (by decide +kernel)

def bisection1_0_47 : Checked .priority (tri ⟨grid 277881028608000,grid 16777216000000⟩ ⟨grid 305669131468800,grid 25165824000000⟩ ⟨grid 291775080038400,grid 37748736000000⟩) :=
  Checked.join .xy part81 part82 (by decide +kernel)

def bisection1_0_48 : Checked .priority (tri ⟨grid 277881028608000,grid 16777216000000⟩ ⟨grid 305669131468800,grid 25165824000000⟩ ⟨grid 277881028608000,grid 50331648000000⟩) :=
  Checked.join .yz part80 bisection1_0_47 (by decide +kernel)

def bisection1_0_49 : Checked .priority (tri ⟨grid 277881028608000,grid 16777216000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 277881028608000,grid 50331648000000⟩) :=
  Checked.join .xy bisection1_0_46 bisection1_0_48 (by decide +kernel)

def bisection1_0_50 : Checked .priority (tri ⟨grid 277881028608000,grid 16777216000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 222304822886400,grid 67108864000000⟩) :=
  Checked.join .yz part71 bisection1_0_49 (by decide +kernel)

def bisection1_0_51 : Checked .priority (tri ⟨grid 222304822886400,0⟩ ⟨grid 333457234329600,grid 33554432000000⟩ ⟨grid 222304822886400,grid 67108864000000⟩) :=
  Checked.join .xy bisection1_0_50 part83 (by decide +kernel)

def bisection1_0_52 : Checked .priority (tri ⟨grid 361245337190400,grid 8388608000000⟩ ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 361245337190400,grid 25165824000000⟩) :=
  Checked.join .xy part85 part86 (by decide +kernel)

def bisection1_0_53 : Checked .priority (tri ⟨grid 361245337190400,grid 8388608000000⟩ ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩) :=
  Checked.join .yz part84 bisection1_0_52 (by decide +kernel)

def bisection1_0_54 : Checked .priority (tri ⟨grid 333457234329600,0⟩ ⟨grid 389033440051200,grid 16777216000000⟩ ⟨grid 333457234329600,grid 33554432000000⟩) :=
  Checked.join .xy bisection1_0_53 part87 (by decide +kernel)

def bisection1_0_55 : Checked .priority (tri ⟨grid 389033440051200,0⟩ ⟨grid 416821542912000,grid 8388608000000⟩ ⟨grid 389033440051200,grid 16777216000000⟩) :=
  Checked.join .xy part88 part89 (by decide +kernel)

def bisection1_0_56 : Checked .priority (tri ⟨grid 416821542912000,0⟩ ⟨grid 430715594342400,grid 4194304000000⟩ ⟨grid 416821542912000,grid 8388608000000⟩) :=
  Checked.join .xy part90 part91 (by decide +kernel)

def bisection1_0_57 : Checked .priority (tri ⟨grid 416821542912000,0⟩ ⟨grid 430715594342400,0⟩ ⟨grid 423768568627200,grid 2097152000000⟩) :=
  Checked.join .xy part94 part95 (by decide +kernel)

def bisection1_0_58 : Checked .priority (tri ⟨grid 416821542912000,0⟩ ⟨grid 430715594342400,0⟩ ⟨grid 430715594342400,grid 4194304000000⟩) :=
  Checked.join .xz part93 bisection1_0_57 (by decide +kernel)

def bisection1_0_59 : Checked .priority (tri ⟨grid 416821542912000,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 430715594342400,grid 4194304000000⟩) :=
  Checked.join .xy part92 bisection1_0_58 (by decide +kernel)

def bisection1_0_60 : Checked .priority (tri ⟨grid 416821542912000,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 416821542912000,grid 8388608000000⟩) :=
  Checked.join .yz bisection1_0_56 bisection1_0_59 (by decide +kernel)

def bisection1_0_61 : Checked .priority (tri ⟨grid 389033440051200,0⟩ ⟨grid 416821542912000,0⟩ ⟨grid 416821542912000,grid 8388608000000⟩) :=
  Checked.join .xz part96 part97 (by decide +kernel)

def bisection1_0_62 : Checked .priority (tri ⟨grid 389033440051200,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 416821542912000,grid 8388608000000⟩) :=
  Checked.join .xy bisection1_0_60 bisection1_0_61 (by decide +kernel)

def bisection1_0_63 : Checked .priority (tri ⟨grid 389033440051200,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 389033440051200,grid 16777216000000⟩) :=
  Checked.join .yz bisection1_0_55 bisection1_0_62 (by decide +kernel)

def bisection1_0_64 : Checked .priority (tri ⟨grid 361245337190400,grid 8388608000000⟩ ⟨grid 375139388620800,grid 4194304000000⟩ ⟨grid 389033440051200,grid 16777216000000⟩) :=
  Checked.join .xz part99 part100 (by decide +kernel)

def bisection1_0_65 : Checked .priority (tri ⟨grid 361245337190400,grid 8388608000000⟩ ⟨grid 389033440051200,0⟩ ⟨grid 389033440051200,grid 16777216000000⟩) :=
  Checked.join .xy part98 bisection1_0_64 (by decide +kernel)

def bisection1_0_66 : Checked .priority (tri ⟨grid 333457234329600,0⟩ ⟨grid 389033440051200,0⟩ ⟨grid 389033440051200,grid 16777216000000⟩) :=
  Checked.join .xz bisection1_0_65 part101 (by decide +kernel)

def bisection1_0_67 : Checked .priority (tri ⟨grid 333457234329600,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 389033440051200,grid 16777216000000⟩) :=
  Checked.join .xy bisection1_0_63 bisection1_0_66 (by decide +kernel)

def bisection1_0_68 : Checked .priority (tri ⟨grid 333457234329600,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 333457234329600,grid 33554432000000⟩) :=
  Checked.join .yz bisection1_0_54 bisection1_0_67 (by decide +kernel)

def bisection1_0_69 : Checked .priority (tri ⟨grid 222304822886400,0⟩ ⟨grid 333457234329600,0⟩ ⟨grid 333457234329600,grid 33554432000000⟩) :=
  Checked.join .xz part102 part103 (by decide +kernel)

def bisection1_0_70 : Checked .priority (tri ⟨grid 222304822886400,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 333457234329600,grid 33554432000000⟩) :=
  Checked.join .xy bisection1_0_68 bisection1_0_69 (by decide +kernel)

def bisection1_0_71 : Checked .priority (tri ⟨grid 222304822886400,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 222304822886400,grid 67108864000000⟩) :=
  Checked.join .yz bisection1_0_51 bisection1_0_70 (by decide +kernel)

def bisection1_0_72 : Checked .priority (tri ⟨0,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 222304822886400,grid 67108864000000⟩) :=
  Checked.join .xy bisection1_0_71 part104 (by decide +kernel)

def bisection1_0_73 : Checked .priority (tri ⟨0,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 444609645772800,grid 134217728000000⟩) :=
  Checked.join .xz bisection1_0_39 bisection1_0_72 (by decide +kernel)

def root1_0 : Checked .priority (tri ⟨0,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 444609645772800,grid 134217728000000⟩) := bisection1_0_73

end R65.Rate.Tables
