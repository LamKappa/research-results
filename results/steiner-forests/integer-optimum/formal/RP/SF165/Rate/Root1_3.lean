import RP.SF165.Rate.Part158
import RP.SF165.Rate.Part159
import RP.SF165.Rate.Part160
import RP.SF165.Rate.Part161
import RP.SF165.Rate.Part162
import RP.SF165.Rate.Part163
import RP.SF165.Rate.Part164
import RP.SF165.Rate.Part165
import RP.SF165.Rate.Part166
import RP.SF165.Rate.Part167
import RP.SF165.Rate.Part168
import RP.SF165.Rate.Part169
import RP.SF165.Rate.Part170
import RP.SF165.Rate.Part171
import RP.SF165.Rate.Part172
import RP.SF165.Rate.Part173
import RP.SF165.Rate.Part174
import RP.SF165.Rate.Part175
import RP.SF165.Rate.Part176
import RP.SF165.Rate.Part177
import RP.SF165.Rate.Part178
import RP.SF165.Rate.Part179
import RP.SF165.Rate.Part180
import RP.SF165.Rate.Part181
import RP.SF165.Rate.Part182
import RP.SF165.Rate.Part183
import RP.SF165.Rate.Part184
import RP.SF165.Rate.Part185
import RP.SF165.Rate.Part186
import RP.SF165.Rate.Part187
import RP.SF165.Rate.Part188
import RP.SF165.Rate.Part189
import RP.SF165.Rate.Part190
import RP.SF165.Rate.Part191
import RP.SF165.Rate.Part192
import RP.SF165.Rate.Part193
import RP.SF165.Rate.Part194
import RP.SF165.Rate.Part195
import RP.SF165.Rate.Part196
import RP.SF165.Rate.Part197
import RP.SF165.Rate.Part198
import RP.SF165.Rate.Part199
import RP.SF165.Rate.Part200
import RP.SF165.Rate.Part201
import RP.SF165.Rate.Part202
import RP.SF165.Rate.Part203
import RP.SF165.Rate.Part204
import RP.SF165.Rate.Part205
import RP.SF165.Rate.Part206
import RP.SF165.Rate.Part207
import RP.SF165.Rate.Part208
import RP.SF165.Rate.Part209
import RP.SF165.Rate.Part210
import RP.SF165.Rate.Part211
import RP.SF165.Rate.Part212
import RP.SF165.Rate.Part213
import RP.SF165.Rate.Part214
import RP.SF165.Rate.Part215
import RP.SF165.Rate.Part216
import RP.SF165.Rate.Part217
import RP.SF165.Rate.Part218
import RP.SF165.Rate.Part219
import RP.SF165.Rate.Part220
import RP.SF165.Rate.Part221
import RP.SF165.Rate.Part222
import RP.SF165.Rate.Part223
import RP.SF165.Rate.Part224
import RP.SF165.Rate.Part225
import RP.SF165.Rate.Part226
import RP.SF165.Rate.Part227
import RP.SF165.Rate.Part228
import RP.SF165.Rate.Part229
import RP.SF165.Rate.Part230
import RP.SF165.Rate.Part231
import RP.SF165.Rate.Part232
import RP.SF165.Rate.Part233
import RP.SF165.Rate.Part234

namespace R65.Rate.Tables
set_option maxHeartbeats 1000000

def bisection1_3_0 : Checked .priority (tri ⟨grid 437662620057600,grid 266338304000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz part158 part159 (by decide +kernel)

def bisection1_3_1 : Checked .priority (tri ⟨grid 430715594342400,grid 264241152000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_0 part160 (by decide +kernel)

def bisection1_3_2 : Checked .priority (tri ⟨grid 428978837913600,grid 267911168000000⟩ ⟨grid 427242081484800,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩) :=
  Checked.join .yz part161 part162 (by decide +kernel)

def bisection1_3_3 : Checked .priority (tri ⟨grid 427242081484800,grid 267386880000000⟩ ⟨grid 427242081484800,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_2 part163 (by decide +kernel)

def bisection1_3_4 : Checked .priority (tri ⟨grid 427242081484800,grid 267386880000000⟩ ⟨grid 423768568627200,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_3 part164 (by decide +kernel)

def bisection1_3_5 : Checked .priority (tri ⟨grid 423768568627200,grid 266338304000000⟩ ⟨grid 423768568627200,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_4 part165 (by decide +kernel)

def bisection1_3_6 : Checked .priority (tri ⟨grid 418558299340800,grid 267911168000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 420295055769600,grid 268435456000000⟩) :=
  Checked.join .yz part167 part168 (by decide +kernel)

def bisection1_3_7 : Checked .priority (tri ⟨grid 420295055769600,grid 267386880000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 420295055769600,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_6 part169 (by decide +kernel)

def bisection1_3_8 : Checked .priority (tri ⟨grid 420295055769600,grid 267386880000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 423768568627200,grid 268435456000000⟩) :=
  Checked.join .yz part166 bisection1_3_7 (by decide +kernel)

def bisection1_3_9 : Checked .priority (tri ⟨grid 423768568627200,grid 266338304000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 423768568627200,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_8 part170 (by decide +kernel)

def bisection1_3_10 : Checked .priority (tri ⟨grid 423768568627200,grid 266338304000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_5 bisection1_3_9 (by decide +kernel)

def bisection1_3_11 : Checked .priority (tri ⟨grid 430715594342400,grid 264241152000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 430715594342400,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_10 part171 (by decide +kernel)

def bisection1_3_12 : Checked .priority (tri ⟨grid 430715594342400,grid 264241152000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_1 bisection1_3_11 (by decide +kernel)

def bisection1_3_13 : Checked .priority (tri ⟨grid 423768568627200,grid 262144000000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 430715594342400,grid 264241152000000⟩) :=
  Checked.join .yz part172 part173 (by decide +kernel)

def bisection1_3_14 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 430715594342400,grid 264241152000000⟩) :=
  Checked.join .xz bisection1_3_13 part174 (by decide +kernel)

def bisection1_3_15 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_12 bisection1_3_14 (by decide +kernel)

def bisection1_3_16 : Checked .priority (tri ⟨grid 415084786483200,grid 267911168000000⟩ ⟨grid 413348030054400,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .yz part175 part176 (by decide +kernel)

def bisection1_3_17 : Checked .priority (tri ⟨grid 413348030054400,grid 267386880000000⟩ ⟨grid 413348030054400,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_16 part177 (by decide +kernel)

def bisection1_3_18 : Checked .priority (tri ⟨grid 413348030054400,grid 267386880000000⟩ ⟨grid 409874517196800,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_17 part178 (by decide +kernel)

def bisection1_3_19 : Checked .priority (tri ⟨grid 409874517196800,grid 266338304000000⟩ ⟨grid 409874517196800,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_18 part179 (by decide +kernel)

def bisection1_3_20 : Checked .priority (tri ⟨grid 409874517196800,grid 266338304000000⟩ ⟨grid 402927491481600,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_19 part180 (by decide +kernel)

def bisection1_3_21 : Checked .priority (tri ⟨grid 402927491481600,grid 264241152000000⟩ ⟨grid 402927491481600,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_20 part181 (by decide +kernel)

def bisection1_3_22 : Checked .priority (tri ⟨grid 402927491481600,grid 264241152000000⟩ ⟨grid 389033440051200,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_21 part182 (by decide +kernel)

def bisection1_3_23 : Checked .priority (tri ⟨grid 415084786483200,grid 266862592000000⟩ ⟨grid 413348030054400,grid 267386880000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .yz part183 part184 (by decide +kernel)

def bisection1_3_24 : Checked .priority (tri ⟨grid 413348030054400,grid 265289728000000⟩ ⟨grid 413348030054400,grid 267386880000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_23 part185 (by decide +kernel)

def bisection1_3_25 : Checked .priority (tri ⟨grid 413348030054400,grid 265289728000000⟩ ⟨grid 409874517196800,grid 266338304000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_24 part186 (by decide +kernel)

def bisection1_3_26 : Checked .priority (tri ⟨grid 409874517196800,grid 262144000000000⟩ ⟨grid 409874517196800,grid 266338304000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_25 part187 (by decide +kernel)

def bisection1_3_27 : Checked .priority (tri ⟨grid 409874517196800,grid 262144000000000⟩ ⟨grid 402927491481600,grid 264241152000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_26 part188 (by decide +kernel)

def bisection1_3_28 : Checked .priority (tri ⟨grid 416821542912000,grid 264241152000000⟩ ⟨grid 413348030054400,grid 265289728000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .yz part189 part190 (by decide +kernel)

def bisection1_3_29 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 413348030054400,grid 265289728000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_28 part191 (by decide +kernel)

def bisection1_3_30 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 409874517196800,grid 262144000000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_29 part192 (by decide +kernel)

def bisection1_3_31 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 402927491481600,grid 264241152000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_27 bisection1_3_30 (by decide +kernel)

def bisection1_3_32 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 389033440051200,grid 268435456000000⟩ ⟨grid 416821542912000,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_22 bisection1_3_31 (by decide +kernel)

def bisection1_3_33 : Checked .priority (tri ⟨grid 416821542912000,grid 260046848000000⟩ ⟨grid 389033440051200,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_15 bisection1_3_32 (by decide +kernel)

def bisection1_3_34 : Checked .priority (tri ⟨grid 389033440051200,grid 251658240000000⟩ ⟨grid 389033440051200,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_33 part193 (by decide +kernel)

def bisection1_3_35 : Checked .priority (tri ⟨grid 389033440051200,grid 251658240000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_34 part194 (by decide +kernel)

def bisection1_3_36 : Checked .priority (tri ⟨grid 333457234329600,grid 234881024000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_35 part195 (by decide +kernel)

def bisection1_3_37 : Checked .priority (tri ⟨grid 263986977177600,grid 264241152000000⟩ ⟨grid 250092925747200,grid 268435456000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩) :=
  Checked.join .yz part197 part198 (by decide +kernel)

def bisection1_3_38 : Checked .priority (tri ⟨grid 250092925747200,grid 260046848000000⟩ ⟨grid 250092925747200,grid 268435456000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_37 part199 (by decide +kernel)

def bisection1_3_39 : Checked .priority (tri ⟨grid 236198874316800,grid 264241152000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 250092925747200,grid 268435456000000⟩) :=
  Checked.join .yz part200 part201 (by decide +kernel)

def bisection1_3_40 : Checked .priority (tri ⟨grid 250092925747200,grid 260046848000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 250092925747200,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_39 part202 (by decide +kernel)

def bisection1_3_41 : Checked .priority (tri ⟨grid 250092925747200,grid 260046848000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_38 bisection1_3_40 (by decide +kernel)

def bisection1_3_42 : Checked .priority (tri ⟨grid 263986977177600,grid 255852544000000⟩ ⟨grid 250092925747200,grid 260046848000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩) :=
  Checked.join .yz part203 part204 (by decide +kernel)

def bisection1_3_43 : Checked .priority (tri ⟨grid 277881028608000,grid 251658240000000⟩ ⟨grid 250092925747200,grid 260046848000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_42 part205 (by decide +kernel)

def bisection1_3_44 : Checked .priority (tri ⟨grid 277881028608000,grid 251658240000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 277881028608000,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_41 bisection1_3_43 (by decide +kernel)

def bisection1_3_45 : Checked .priority (tri ⟨grid 277881028608000,grid 251658240000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩) :=
  Checked.join .yz part196 bisection1_3_44 (by decide +kernel)

def bisection1_3_46 : Checked .priority (tri ⟨grid 333457234329600,grid 234881024000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 333457234329600,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_45 part206 (by decide +kernel)

def bisection1_3_47 : Checked .priority (tri ⟨grid 333457234329600,grid 234881024000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_36 bisection1_3_46 (by decide +kernel)

def bisection1_3_48 : Checked .priority (tri ⟨grid 222304822886400,grid 201326592000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_47 part207 (by decide +kernel)

def bisection1_3_49 : Checked .priority (tri ⟨grid 208410771456000,grid 264241152000000⟩ ⟨grid 194516720025600,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .yz part208 part209 (by decide +kernel)

def bisection1_3_50 : Checked .priority (tri ⟨grid 194516720025600,grid 260046848000000⟩ ⟨grid 194516720025600,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_49 part210 (by decide +kernel)

def bisection1_3_51 : Checked .priority (tri ⟨grid 194516720025600,grid 260046848000000⟩ ⟨grid 166728617164800,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_50 part211 (by decide +kernel)

def bisection1_3_52 : Checked .priority (tri ⟨grid 166728617164800,grid 251658240000000⟩ ⟨grid 166728617164800,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_51 part212 (by decide +kernel)

def bisection1_3_53 : Checked .priority (tri ⟨grid 138940514304000,grid 260046848000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩ ⟨grid 166728617164800,grid 268435456000000⟩) :=
  Checked.join .yz part213 part214 (by decide +kernel)

def bisection1_3_54 : Checked .priority (tri ⟨grid 166728617164800,grid 251658240000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩ ⟨grid 166728617164800,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_53 part215 (by decide +kernel)

def bisection1_3_55 : Checked .priority (tri ⟨grid 166728617164800,grid 251658240000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_52 bisection1_3_54 (by decide +kernel)

def bisection1_3_56 : Checked .priority (tri ⟨grid 138940514304000,grid 243269632000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩ ⟨grid 166728617164800,grid 251658240000000⟩) :=
  Checked.join .yz part216 part217 (by decide +kernel)

def bisection1_3_57 : Checked .priority (tri ⟨grid 111152411443200,grid 234881024000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩ ⟨grid 166728617164800,grid 251658240000000⟩) :=
  Checked.join .xz bisection1_3_56 part218 (by decide +kernel)

def bisection1_3_58 : Checked .priority (tri ⟨grid 111152411443200,grid 234881024000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_55 bisection1_3_57 (by decide +kernel)

def bisection1_3_59 : Checked .priority (tri ⟨grid 55576205721600,grid 251658240000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩) :=
  Checked.join .yz part219 part220 (by decide +kernel)

def bisection1_3_60 : Checked .priority (tri ⟨grid 111152411443200,grid 234881024000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 111152411443200,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_59 part221 (by decide +kernel)

def bisection1_3_61 : Checked .priority (tri ⟨grid 111152411443200,grid 234881024000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_58 bisection1_3_60 (by decide +kernel)

def bisection1_3_62 : Checked .priority (tri ⟨grid 208410771456000,grid 255852544000000⟩ ⟨grid 194516720025600,grid 260046848000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .yz part222 part223 (by decide +kernel)

def bisection1_3_63 : Checked .priority (tri ⟨grid 194516720025600,grid 243269632000000⟩ ⟨grid 194516720025600,grid 260046848000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_62 part224 (by decide +kernel)

def bisection1_3_64 : Checked .priority (tri ⟨grid 194516720025600,grid 243269632000000⟩ ⟨grid 166728617164800,grid 251658240000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_63 part225 (by decide +kernel)

def bisection1_3_65 : Checked .priority (tri ⟨grid 166728617164800,grid 218103808000000⟩ ⟨grid 166728617164800,grid 251658240000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_64 part226 (by decide +kernel)

def bisection1_3_66 : Checked .priority (tri ⟨grid 166728617164800,grid 218103808000000⟩ ⟨grid 111152411443200,grid 234881024000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_65 part227 (by decide +kernel)

def bisection1_3_67 : Checked .priority (tri ⟨grid 222304822886400,grid 234881024000000⟩ ⟨grid 194516720025600,grid 243269632000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .yz part228 part229 (by decide +kernel)

def bisection1_3_68 : Checked .priority (tri ⟨grid 222304822886400,grid 201326592000000⟩ ⟨grid 194516720025600,grid 243269632000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_67 part230 (by decide +kernel)

def bisection1_3_69 : Checked .priority (tri ⟨grid 222304822886400,grid 201326592000000⟩ ⟨grid 166728617164800,grid 218103808000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_68 part231 (by decide +kernel)

def bisection1_3_70 : Checked .priority (tri ⟨grid 222304822886400,grid 201326592000000⟩ ⟨grid 111152411443200,grid 234881024000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_66 bisection1_3_69 (by decide +kernel)

def bisection1_3_71 : Checked .priority (tri ⟨grid 222304822886400,grid 201326592000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 222304822886400,grid 268435456000000⟩) :=
  Checked.join .xy bisection1_3_61 bisection1_3_70 (by decide +kernel)

def bisection1_3_72 : Checked .priority (tri ⟨grid 222304822886400,grid 201326592000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .yz bisection1_3_48 bisection1_3_71 (by decide +kernel)

def bisection1_3_73 : Checked .priority (tri ⟨grid 111152411443200,grid 167772160000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 222304822886400,grid 201326592000000⟩) :=
  Checked.join .yz part232 part233 (by decide +kernel)

def bisection1_3_74 : Checked .priority (tri ⟨0,grid 134217728000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 222304822886400,grid 201326592000000⟩) :=
  Checked.join .xz bisection1_3_73 part234 (by decide +kernel)

def bisection1_3_75 : Checked .priority (tri ⟨0,grid 134217728000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) :=
  Checked.join .xz bisection1_3_72 bisection1_3_74 (by decide +kernel)

def root1_3 : Checked .priority (tri ⟨0,grid 134217728000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩) := bisection1_3_75

end R65.Rate.Tables
