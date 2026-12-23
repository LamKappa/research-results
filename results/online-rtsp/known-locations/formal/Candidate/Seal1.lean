import Candidate.PricingSheet1
import Candidate.Tab1_000
import Candidate.Tab1_001
import Candidate.Tab1_002
import Candidate.Tab1_003
import Candidate.Tab1_004
import Candidate.Tab1_005
import Candidate.Tab1_006
import Candidate.Tab1_007
import Candidate.Tab1_008
import Candidate.Tab1_009
import Candidate.Tab1_010
import Candidate.Tab1_011
import Candidate.Tab1_012
import Candidate.Tab1_013
import Candidate.Tab1_014
import Candidate.Tab1_015
import Candidate.Tab1_016
import Candidate.Tab1_017
import Candidate.Tab1_018
import Candidate.Tab1_019
import Candidate.Tab1_020
import Candidate.Tab1_021
import Candidate.Tab1_022
import Candidate.Tab1_023
import Candidate.Tab1_024
import Candidate.Tab1_025
import Candidate.Tab1_026
import Candidate.Tab1_027
import Candidate.Tab1_028
import Candidate.Tab1_029
import Candidate.Tab1_030
import Candidate.Tab1_031
import Candidate.Tab1_032
import Candidate.Tab1_033
import Candidate.Tab1_034
import Candidate.Tab1_035
import Candidate.Tab1_036
import Candidate.Tab1_037
import Candidate.Tab1_038
import Candidate.Tab1_039
import Candidate.Tab1_040
import Candidate.Tab1_041
import Candidate.Tab1_042
import Candidate.Tab1_043
import Candidate.Tab1_044
import Candidate.Tab1_045
import Candidate.Tab1_046
import Candidate.Tab1_047
import Candidate.Tab1_048
import Candidate.Tab1_049
import Candidate.Tab1_050
import Candidate.Tab1_051
import Candidate.Tab1_052
import Candidate.Tab1_053
import Candidate.Tab1_054
import Candidate.Tab1_055
import Candidate.Tab1_056
import Candidate.Tab1_057
import Candidate.Tab1_058
import Candidate.Tab1_059
import Candidate.Tab1_060
import Candidate.Tab1_061
import Candidate.Tab1_062
import Candidate.Tab1_063
import Candidate.Tab1_064
import Candidate.Tab1_065
import Candidate.Tab1_066
import Candidate.Tab1_067
import Candidate.Tab1_068
import Candidate.Tab1_069
import Candidate.Tab1_070
import Candidate.Tab1_071
import Candidate.Tab1_072
import Candidate.Tab1_073
import Candidate.Tab1_074
import Candidate.Tab1_075
import Candidate.Tab1_076
import Candidate.Tab1_077
import Candidate.Tab1_078
import Candidate.Tab1_079
import Candidate.Tab1_080
import Candidate.Tab1_081
import Candidate.Tab1_082
import Candidate.Tab1_083
import Candidate.Tab1_084
import Candidate.Tab1_085
import Candidate.Tab1_086
import Candidate.Tab1_087
import Candidate.Tab1_088
import Candidate.Tab1_089
import Candidate.Tab1_090
import Candidate.Tab1_091
import Candidate.Tab1_092
import Candidate.Tab1_093
import Candidate.Tab1_094
import Candidate.Tab1_095
import Candidate.Tab1_096
import Candidate.Tab1_097
import Candidate.Tab1_098
import Candidate.Tab1_099
import Candidate.Tab1_100
import Candidate.Tab1_101
import Candidate.Tab1_102
import Candidate.Tab1_103
import Candidate.Tab1_104
import Candidate.Tab1_105
import Candidate.Tab1_106
import Candidate.Tab1_107
import Candidate.Tab1_108
import Candidate.Tab1_109
import Candidate.Tab1_110
import Candidate.Tab1_111
import Candidate.Tab1_112
import Candidate.Tab1_113
import Candidate.Tab1_114
import Candidate.Tab1_115
import Candidate.Tab1_116
import Candidate.Tab1_117
import Candidate.Tab1_118
import Candidate.Tab1_119
import Candidate.Tab1_120
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_n1_17_348 : n1_17_348.accept 1 ⟨⟨5120000000,10240000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_17_189 done_f1_195_348 (by decide +kernel)
theorem done_n1_355_553 : n1_355_553.accept 1 ⟨⟨5120000000,10240000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_355_490 done_f1_496_553 (by decide +kernel)
theorem done_n1_17_553 : n1_17_553.accept 1 ⟨⟨5120000000,10240000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_17_348 done_n1_355_553 (by decide +kernel)
theorem done_n1_7_553 : n1_7_553.accept 1 ⟨⟨0,10240000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7 done_n1_17_553 (by decide +kernel)
theorem done_n1_731_949 : n1_731_949.accept 1 ⟨⟨10240000000,20480000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_731_854 done_f1_860_949 (by decide +kernel)
theorem done_n1_564_949 : n1_564_949.accept 1 ⟨⟨10240000000,20480000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_564_724 done_n1_731_949 (by decide +kernel)
theorem done_n1_957_1208 : n1_957_1208.accept 1 ⟨⟨10240000000,20480000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_957_1081 done_f1_1088_1208 (by decide +kernel)
theorem done_n1_564_1208 : n1_564_1208.accept 1 ⟨⟨10240000000,20480000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_564_949 done_n1_957_1208 (by decide +kernel)
theorem done_n1_1217_1464 : n1_1217_1464.accept 1 ⟨⟨10240000000,20480000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1217_1337 done_f1_1344_1464 (by decide +kernel)
theorem done_n1_1472_1719 : n1_1472_1719.accept 1 ⟨⟨10240000000,20480000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1472_1592 done_f1_1599_1719 (by decide +kernel)
theorem done_n1_1217_1719 : n1_1217_1719.accept 1 ⟨⟨10240000000,20480000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_1217_1464 done_n1_1472_1719 (by decide +kernel)
theorem done_n1_564_1719 : n1_564_1719.accept 1 ⟨⟨10240000000,20480000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_564_1208 done_n1_1217_1719 (by decide +kernel)
theorem done_n1_1729_1924 : n1_1729_1924.accept 1 ⟨⟨10240000000,20480000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1729_1825 done_f1_1832_1924 (by decide +kernel)
theorem done_n1_1932_2167 : n1_1932_2167.accept 1 ⟨⟨10240000000,20480000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1932_2044 done_f1_2051_2167 (by decide +kernel)
theorem done_n1_1729_2167 : n1_1729_2167.accept 1 ⟨⟨10240000000,20480000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_1729_1924 done_n1_1932_2167 (by decide +kernel)
theorem done_n1_2176_2442 : n1_2176_2442.accept 1 ⟨⟨10240000000,20480000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2176_2355 done_f1_2362_2442 (by decide +kernel)
theorem done_n1_1729_2442 : n1_1729_2442.accept 1 ⟨⟨10240000000,20480000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_1729_2167 done_n1_2176_2442 (by decide +kernel)
theorem done_n1_564_2442 : n1_564_2442.accept 1 ⟨⟨10240000000,20480000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_564_1719 done_n1_1729_2442 (by decide +kernel)
theorem done_n1_7_2442 : n1_7_2442.accept 1 ⟨⟨0,20480000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_7_553 done_n1_564_2442 (by decide +kernel)
theorem done_n1_2610_2828 : n1_2610_2828.accept 1 ⟨⟨20480000000,30720000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2610_2755 done_f1_2760_2828 (by decide +kernel)
theorem done_n1_2836_3123 : n1_2836_3123.accept 1 ⟨⟨20480000000,30720000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2836_2936 done_f1_2945_3123 (by decide +kernel)
theorem done_n1_2610_3123 : n1_2610_3123.accept 1 ⟨⟨20480000000,30720000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_2610_2828 done_n1_2836_3123 (by decide +kernel)
theorem done_n1_3282_3469 : n1_3282_3469.accept 1 ⟨⟨30720000000,35840000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3282_3328 done_f1_3335_3469 (by decide +kernel)
theorem done_n1_3187_3469 : n1_3187_3469.accept 1 ⟨⟨30720000000,35840000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3187_3276 done_n1_3282_3469 (by decide +kernel)
theorem done_n1_3474_3662 : n1_3474_3662.accept 1 ⟨⟨35840000000,40960000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3474 done_f1_3497_3662 (by decide +kernel)
theorem done_n1_3187_3662 : n1_3187_3662.accept 1 ⟨⟨30720000000,40960000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_3187_3469 done_n1_3474_3662 (by decide +kernel)
theorem done_n1_3130_3662 : n1_3130_3662.accept 1 ⟨⟨30720000000,40960000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3130_3179 done_n1_3187_3662 (by decide +kernel)
theorem done_n1_2610_3662 : n1_2610_3662.accept 1 ⟨⟨20480000000,40960000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_2610_3123 done_n1_3130_3662 (by decide +kernel)
theorem done_n1_2453_3662 : n1_2453_3662.accept 1 ⟨⟨20480000000,40960000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2453_2601 done_n1_2610_3662 (by decide +kernel)
theorem done_n1_3945_4168 : n1_3945_4168.accept 1 ⟨⟨35840000000,40960000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3945_3999 done_f1_4007_4168 (by decide +kernel)
theorem done_n1_3945_4205 : n1_3945_4205.accept 1 ⟨⟨35840000000,40960000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_3945_4168 done_f1_4173_4205 (by decide +kernel)
theorem done_n1_3836_4205 : n1_3836_4205.accept 1 ⟨⟨30720000000,40960000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3836_3938 done_n1_3945_4205 (by decide +kernel)
theorem done_n1_3836_4298 : n1_3836_4298.accept 1 ⟨⟨30720000000,40960000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_3836_4205 done_f1_4211_4298 (by decide +kernel)
theorem done_n1_3673_4298 : n1_3673_4298.accept 1 ⟨⟨20480000000,40960000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3673_3827 done_n1_3836_4298 (by decide +kernel)
theorem done_n1_4306_4557 : n1_4306_4557.accept 1 ⟨⟨20480000000,40960000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4306_4426 done_f1_4433_4557 (by decide +kernel)
theorem done_n1_3673_4557 : n1_3673_4557.accept 1 ⟨⟨20480000000,40960000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_3673_4298 done_n1_4306_4557 (by decide +kernel)
theorem done_n1_2453_4557 : n1_2453_4557.accept 1 ⟨⟨20480000000,40960000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_2453_3662 done_n1_3673_4557 (by decide +kernel)
theorem done_n1_4567_4814 : n1_4567_4814.accept 1 ⟨⟨20480000000,40960000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4567_4687 done_f1_4694_4814 (by decide +kernel)
theorem done_n1_4822_5053 : n1_4822_5053.accept 1 ⟨⟨20480000000,40960000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4822_4940 done_f1_4947_5053 (by decide +kernel)
theorem done_n1_4567_5053 : n1_4567_5053.accept 1 ⟨⟨20480000000,40960000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_4567_4814 done_n1_4822_5053 (by decide +kernel)
theorem done_n1_5062_5267 : n1_5062_5267.accept 1 ⟨⟨20480000000,40960000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5062_5172 done_f1_5178_5267 (by decide +kernel)
theorem done_n1_5062_5438 : n1_5062_5438.accept 1 ⟨⟨20480000000,40960000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_5062_5267 done_f1_5275_5438 (by decide +kernel)
theorem done_n1_4567_5438 : n1_4567_5438.accept 1 ⟨⟨20480000000,40960000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_4567_5053 done_n1_5062_5438 (by decide +kernel)
theorem done_n1_2453_5438 : n1_2453_5438.accept 1 ⟨⟨20480000000,40960000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_2453_4557 done_n1_4567_5438 (by decide +kernel)
theorem done_n1_5448_5657 : n1_5448_5657.accept 1 ⟨⟨20480000000,40960000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5448_5558 done_f1_5565_5657 (by decide +kernel)
theorem done_n1_5448_5818 : n1_5448_5818.accept 1 ⟨⟨20480000000,40960000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_5448_5657 done_f1_5665_5818 (by decide +kernel)
theorem done_n1_5826_6021 : n1_5826_6021.accept 1 ⟨⟨20480000000,40960000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5826_5938 done_f1_5945_6021 (by decide +kernel)
theorem done_n1_5448_6021 : n1_5448_6021.accept 1 ⟨⟨20480000000,40960000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_5448_5818 done_n1_5826_6021 (by decide +kernel)
theorem done_n1_2453_6021 : n1_2453_6021.accept 1 ⟨⟨20480000000,40960000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_2453_5438 done_n1_5448_6021 (by decide +kernel)
theorem done_n1_7_6021 : n1_7_6021.accept 1 ⟨⟨0,40960000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_7_2442 done_n1_2453_6021 (by decide +kernel)
theorem done_n1_6124_6327 : n1_6124_6327.accept 1 ⟨⟨40960000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6124_6238 done_f1_6244_6327 (by decide +kernel)
theorem done_n1_6032_6327 : n1_6032_6327.accept 1 ⟨⟨40960000000,81920000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6032_6116 done_n1_6124_6327 (by decide +kernel)
theorem done_n1_6338_6689 : n1_6338_6689.accept 1 ⟨⟨40960000000,51200000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6338_6514 done_f1_6520_6689 (by decide +kernel)
theorem done_n1_6338_6850 : n1_6338_6850.accept 1 ⟨⟨40960000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_6338_6689 done_f1_6695_6850 (by decide +kernel)
theorem done_n1_7046_7234 : n1_7046_7234.accept 1 ⟨⟨51200000000,61440000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7046_7123 done_f1_7129_7234 (by decide +kernel)
theorem done_n1_7046_7379 : n1_7046_7379.accept 1 ⟨⟨51200000000,61440000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_7046_7234 done_f1_7241_7379 (by decide +kernel)
theorem done_n1_6858_7379 : n1_6858_7379.accept 1 ⟨⟨40960000000,61440000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6858_7038 done_n1_7046_7379 (by decide +kernel)
theorem done_n1_6338_7379 : n1_6338_7379.accept 1 ⟨⟨40960000000,61440000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_6338_6850 done_n1_6858_7379 (by decide +kernel)
theorem done_n1_7486_7692 : n1_7486_7692.accept 1 ⟨⟨61440000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7486_7611 done_f1_7616_7692 (by decide +kernel)
theorem done_n1_7701_7997 : n1_7701_7997.accept 1 ⟨⟨61440000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7701_7850 done_f1_7857_7997 (by decide +kernel)
theorem done_n1_7486_7997 : n1_7486_7997.accept 1 ⟨⟨61440000000,71680000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_7486_7692 done_n1_7701_7997 (by decide +kernel)
theorem done_n1_8003_8234 : n1_8003_8234.accept 1 ⟨⟨71680000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8003_8059 done_f1_8066_8234 (by decide +kernel)
theorem done_n1_7486_8234 : n1_7486_8234.accept 1 ⟨⟨61440000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_7486_7997 done_n1_8003_8234 (by decide +kernel)
theorem done_n1_7386_8234 : n1_7386_8234.accept 1 ⟨⟨61440000000,81920000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_7386_7477 done_n1_7486_8234 (by decide +kernel)
theorem done_n1_6338_8234 : n1_6338_8234.accept 1 ⟨⟨40960000000,81920000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_6338_7379 done_n1_7386_8234 (by decide +kernel)
theorem done_n1_6032_8234 : n1_6032_8234.accept 1 ⟨⟨40960000000,81920000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_6032_6327 done_n1_6338_8234 (by decide +kernel)
theorem done_n1_8385_8624 : n1_8385_8624.accept 1 ⟨⟨51200000000,61440000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8385_8519 done_f1_8526_8624 (by decide +kernel)
theorem done_n1_8245_8624 : n1_8245_8624.accept 1 ⟨⟨40960000000,61440000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8245_8377 done_n1_8385_8624 (by decide +kernel)
theorem done_n1_8245_8787 : n1_8245_8787.accept 1 ⟨⟨40960000000,61440000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_8245_8624 done_f1_8632_8787 (by decide +kernel)
theorem done_n1_8797_9002 : n1_8797_9002.accept 1 ⟨⟨61440000000,71680000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8797_8933 done_f1_8939_9002 (by decide +kernel)
theorem done_n1_9012_9256 : n1_9012_9256.accept 1 ⟨⟨71680000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9012_9133 done_f1_9141_9256 (by decide +kernel)
theorem done_n1_9012_9379 : n1_9012_9379.accept 1 ⟨⟨71680000000,81920000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_9012_9256 done_f1_9262_9379 (by decide +kernel)
theorem done_n1_8797_9379 : n1_8797_9379.accept 1 ⟨⟨61440000000,81920000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_8797_9002 done_n1_9012_9379 (by decide +kernel)
theorem done_n1_9387_9620 : n1_9387_9620.accept 1 ⟨⟨61440000000,81920000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9387_9481 done_f1_9488_9620 (by decide +kernel)
theorem done_n1_8797_9620 : n1_8797_9620.accept 1 ⟨⟨61440000000,81920000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_8797_9379 done_n1_9387_9620 (by decide +kernel)
theorem done_n1_8245_9620 : n1_8245_9620.accept 1 ⟨⟨40960000000,81920000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_8245_8787 done_n1_8797_9620 (by decide +kernel)
theorem done_n1_9629_9818 : n1_9629_9818.accept 1 ⟨⟨40960000000,61440000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9629_9725 done_f1_9732_9818 (by decide +kernel)
theorem done_n1_9827_10014 : n1_9827_10014.accept 1 ⟨⟨61440000000,81920000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9827_9917 done_f1_9923_10014 (by decide +kernel)
theorem done_n1_9827_10155 : n1_9827_10155.accept 1 ⟨⟨61440000000,81920000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_9827_10014 done_f1_10020_10155 (by decide +kernel)
theorem done_n1_9629_10155 : n1_9629_10155.accept 1 ⟨⟨40960000000,81920000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_9629_9818 done_n1_9827_10155 (by decide +kernel)
theorem done_n1_8245_10155 : n1_8245_10155.accept 1 ⟨⟨40960000000,81920000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_8245_9620 done_n1_9629_10155 (by decide +kernel)
theorem done_n1_6032_10155 : n1_6032_10155.accept 1 ⟨⟨40960000000,81920000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_6032_8234 done_n1_8245_10155 (by decide +kernel)
theorem done_n1_10166_10450 : n1_10166_10450.accept 1 ⟨⟨40960000000,81920000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10166_10325 done_f1_10332_10450 (by decide +kernel)
theorem done_n1_10166_10613 : n1_10166_10613.accept 1 ⟨⟨40960000000,81920000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_10166_10450 done_f1_10458_10613 (by decide +kernel)
theorem done_n1_10166_10766 : n1_10166_10766.accept 1 ⟨⟨40960000000,81920000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_10166_10613 done_f1_10621_10766 (by decide +kernel)
theorem done_n1_6032_10766 : n1_6032_10766.accept 1 ⟨⟨40960000000,81920000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_6032_10155 done_n1_10166_10766 (by decide +kernel)
theorem done_n1_7_10766 : n1_7_10766.accept 1 ⟨⟨0,81920000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_7_6021 done_n1_6032_10766 (by decide +kernel)
theorem done_n1_10855_11083 : n1_10855_11083.accept 1 ⟨⟨81920000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10855_10972 done_f1_10979_11083 (by decide +kernel)
theorem done_n1_10777_11083 : n1_10777_11083.accept 1 ⟨⟨81920000000,122880000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10777_10848 done_n1_10855_11083 (by decide +kernel)
theorem done_n1_11138_11400 : n1_11138_11400.accept 1 ⟨⟨122880000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11138_11305 done_f1_11313_11400 (by decide +kernel)
theorem done_n1_11090_11400 : n1_11090_11400.accept 1 ⟨⟨122880000000,143360000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11090_11133 done_n1_11138_11400 (by decide +kernel)
theorem done_n1_11090_11427 : n1_11090_11427.accept 1 ⟨⟨122880000000,163840000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_11090_11400 done_p1_11404 (by decide +kernel)
theorem done_n1_11090_11596 : n1_11090_11596.accept 1 ⟨⟨122880000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_11090_11427 done_f1_11436_11596 (by decide +kernel)
theorem done_n1_10777_11596 : n1_10777_11596.accept 1 ⟨⟨81920000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_10777_11083 done_n1_11090_11596 (by decide +kernel)
theorem done_n1_11604_11795 : n1_11604_11795.accept 1 ⟨⟨81920000000,102400000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11604_11650 done_f1_11657_11795 (by decide +kernel)
theorem done_n1_11604_11936 : n1_11604_11936.accept 1 ⟨⟨81920000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_11604_11795 done_f1_11802_11936 (by decide +kernel)
theorem done_n1_11604_12081 : n1_11604_12081.accept 1 ⟨⟨81920000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_11604_11936 done_f1_11944_12081 (by decide +kernel)
theorem done_n1_10777_12081 : n1_10777_12081.accept 1 ⟨⟨81920000000,163840000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_10777_11596 done_n1_11604_12081 (by decide +kernel)
theorem done_n1_12094_12307 : n1_12094_12307.accept 1 ⟨⟨81920000000,92160000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12094_12198 done_f1_12205_12307 (by decide +kernel)
theorem done_n1_12094_12422 : n1_12094_12422.accept 1 ⟨⟨81920000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_12094_12307 done_f1_12313_12422 (by decide +kernel)
theorem done_n1_12431_12658 : n1_12431_12658.accept 1 ⟨⟨81920000000,92160000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12431_12531 done_f1_12537_12658 (by decide +kernel)
theorem done_n1_12665_12884 : n1_12665_12884.accept 1 ⟨⟨92160000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12665_12793 done_f1_12799_12884 (by decide +kernel)
theorem done_n1_12665_12993 : n1_12665_12993.accept 1 ⟨⟨92160000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_12665_12884 done_f1_12892_12993 (by decide +kernel)
theorem done_n1_12431_12993 : n1_12431_12993.accept 1 ⟨⟨81920000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_12431_12658 done_n1_12665_12993 (by decide +kernel)
theorem done_n1_12094_12993 : n1_12094_12993.accept 1 ⟨⟨81920000000,102400000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_12094_12422 done_n1_12431_12993 (by decide +kernel)
theorem done_n1_13001_13228 : n1_13001_13228.accept 1 ⟨⟨102400000000,122880000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13001_13117 done_f1_13125_13228 (by decide +kernel)
theorem done_n1_12094_13228 : n1_12094_13228.accept 1 ⟨⟨81920000000,122880000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_12094_12993 done_n1_13001_13228 (by decide +kernel)
theorem done_n1_13238_13516 : n1_13238_13516.accept 1 ⟨⟨81920000000,102400000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13238_13411 done_f1_13417_13516 (by decide +kernel)
theorem done_n1_13238_13653 : n1_13238_13653.accept 1 ⟨⟨81920000000,122880000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_13238_13516 done_f1_13523_13653 (by decide +kernel)
theorem done_n1_12094_13653 : n1_12094_13653.accept 1 ⟨⟨81920000000,122880000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_12094_13228 done_n1_13238_13653 (by decide +kernel)
theorem done_n1_13662_13960 : n1_13662_13960.accept 1 ⟨⟨122880000000,163840000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13662_13845 done_f1_13853_13960 (by decide +kernel)
theorem done_n1_12094_13960 : n1_12094_13960.accept 1 ⟨⟨81920000000,163840000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_12094_13653 done_n1_13662_13960 (by decide +kernel)
theorem done_n1_10777_13960 : n1_10777_13960.accept 1 ⟨⟨81920000000,163840000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_10777_12081 done_n1_12094_13960 (by decide +kernel)
theorem done_n1_13970_14208 : n1_13970_14208.accept 1 ⟨⟨81920000000,122880000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13970_14081 done_f1_14089_14208 (by decide +kernel)
theorem done_n1_13970_14323 : n1_13970_14323.accept 1 ⟨⟨81920000000,122880000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_13970_14208 done_f1_14215_14323 (by decide +kernel)
theorem done_n1_13970_14444 : n1_13970_14444.accept 1 ⟨⟨81920000000,163840000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_13970_14323 done_f1_14331_14444 (by decide +kernel)
theorem done_n1_14453_14681 : n1_14453_14681.accept 1 ⟨⟨81920000000,163840000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_14453_14590 done_f1_14597_14681 (by decide +kernel)
theorem done_n1_13970_14681 : n1_13970_14681.accept 1 ⟨⟨81920000000,163840000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_13970_14444 done_n1_14453_14681 (by decide +kernel)
theorem done_n1_10777_14681 : n1_10777_14681.accept 1 ⟨⟨81920000000,163840000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n1_10777_13960 done_n1_13970_14681 (by decide +kernel)
theorem done_n1_7_14681 : n1_7_14681.accept 1 ⟨⟨0,163840000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n1_7_10766 done_n1_10777_14681 (by decide +kernel)
theorem agreed1 : row1.accept 1 initialBox=true := done_n1_7_14681

end OnlineRTSP.Enclose.Scroll
