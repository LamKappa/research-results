import Candidate.PricingSheet3
import Candidate.Tab3_000
import Candidate.Tab3_001
import Candidate.Tab3_002
import Candidate.Tab3_003
import Candidate.Tab3_004
import Candidate.Tab3_005
import Candidate.Tab3_006
import Candidate.Tab3_007
import Candidate.Tab3_008
import Candidate.Tab3_009
import Candidate.Tab3_010
import Candidate.Tab3_011
import Candidate.Tab3_012
import Candidate.Tab3_013
import Candidate.Tab3_014
import Candidate.Tab3_015
import Candidate.Tab3_016
import Candidate.Tab3_017
import Candidate.Tab3_018
import Candidate.Tab3_019
import Candidate.Tab3_020
import Candidate.Tab3_021
import Candidate.Tab3_022
import Candidate.Tab3_023
import Candidate.Tab3_024
import Candidate.Tab3_025
import Candidate.Tab3_026
import Candidate.Tab3_027
import Candidate.Tab3_028
import Candidate.Tab3_029
import Candidate.Tab3_030
import Candidate.Tab3_031
import Candidate.Tab3_032
import Candidate.Tab3_033
import Candidate.Tab3_034
import Candidate.Tab3_035
import Candidate.Tab3_036
import Candidate.Tab3_037
import Candidate.Tab3_038
import Candidate.Tab3_039
import Candidate.Tab3_040
import Candidate.Tab3_041
import Candidate.Tab3_042
import Candidate.Tab3_043
import Candidate.Tab3_044
import Candidate.Tab3_045
import Candidate.Tab3_046
import Candidate.Tab3_047
import Candidate.Tab3_048
import Candidate.Tab3_049
import Candidate.Tab3_050
import Candidate.Tab3_051
import Candidate.Tab3_052
import Candidate.Tab3_053
import Candidate.Tab3_054
import Candidate.Tab3_055
import Candidate.Tab3_056
import Candidate.Tab3_057
import Candidate.Tab3_058
import Candidate.Tab3_059
import Candidate.Tab3_060
import Candidate.Tab3_061
import Candidate.Tab3_062
import Candidate.Tab3_063
import Candidate.Tab3_064
import Candidate.Tab3_065
import Candidate.Tab3_066
import Candidate.Tab3_067
import Candidate.Tab3_068
import Candidate.Tab3_069
import Candidate.Tab3_070
import Candidate.Tab3_071
import Candidate.Tab3_072
import Candidate.Tab3_073
import Candidate.Tab3_074
import Candidate.Tab3_075
import Candidate.Tab3_076
import Candidate.Tab3_077
import Candidate.Tab3_078
import Candidate.Tab3_079
import Candidate.Tab3_080
import Candidate.Tab3_081
import Candidate.Tab3_082
import Candidate.Tab3_083
import Candidate.Tab3_084
import Candidate.Tab3_085
import Candidate.Tab3_086
import Candidate.Tab3_087
import Candidate.Tab3_088
import Candidate.Tab3_089
import Candidate.Tab3_090
import Candidate.Tab3_091
import Candidate.Tab3_092
import Candidate.Tab3_093
import Candidate.Tab3_094
import Candidate.Tab3_095
import Candidate.Tab3_096
import Candidate.Tab3_097
import Candidate.Tab3_098
import Candidate.Tab3_099
import Candidate.Tab3_100
import Candidate.Tab3_101
import Candidate.Tab3_102
import Candidate.Tab3_103
import Candidate.Tab3_104
import Candidate.Tab3_105
import Candidate.Tab3_106
import Candidate.Tab3_107
import Candidate.Tab3_108
import Candidate.Tab3_109
import Candidate.Tab3_110
import Candidate.Tab3_111
import Candidate.Tab3_112
import Candidate.Tab3_113
import Candidate.Tab3_114
import Candidate.Tab3_115
import Candidate.Tab3_116
import Candidate.Tab3_117
import Candidate.Tab3_118
import Candidate.Tab3_119
import Candidate.Tab3_120
import Candidate.Tab3_121
import Candidate.Tab3_122
import Candidate.Tab3_123
import Candidate.Tab3_124
import Candidate.Tab3_125
import Candidate.Tab3_126
import Candidate.Tab3_127
import Candidate.Tab3_128
import Candidate.Tab3_129
import Candidate.Tab3_130
import Candidate.Tab3_131
import Candidate.Tab3_132
import Candidate.Tab3_133
import Candidate.Tab3_134
import Candidate.Tab3_135
import Candidate.Tab3_136
import Candidate.Tab3_137
import Candidate.Tab3_138
import Candidate.Tab3_139
import Candidate.Tab3_140
import Candidate.Tab3_141
import Candidate.Tab3_142
import Candidate.Tab3_143
import Candidate.Tab3_144
import Candidate.Tab3_145
import Candidate.Tab3_146
import Candidate.Tab3_147
import Candidate.Tab3_148
import Candidate.Tab3_149
import Candidate.Tab3_150
import Candidate.Tab3_151
import Candidate.Tab3_152
import Candidate.Tab3_153
import Candidate.Tab3_154
import Candidate.Tab3_155
import Candidate.Tab3_156
import Candidate.Tab3_157
import Candidate.Tab3_158
import Candidate.Tab3_159
import Candidate.Tab3_160
import Candidate.Tab3_161
import Candidate.Tab3_162
import Candidate.Tab3_163
import Candidate.Tab3_164
import Candidate.Tab3_165
import Candidate.Tab3_166
import Candidate.Tab3_167
import Candidate.Tab3_168
import Candidate.Tab3_169
import Candidate.Tab3_170
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_n3_17_271 : n3_17_271.accept 3 ⟨⟨5120000000,10240000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17_144 done_f3_151_271 (by decide +kernel)
theorem done_n3_7_271 : n3_7_271.accept 3 ⟨⟨0,10240000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7 done_n3_17_271 (by decide +kernel)
theorem done_n3_283_563 : n3_283_563.accept 3 ⟨⟨10240000000,20480000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_283_432 done_f3_439_563 (by decide +kernel)
theorem done_n3_571_822 : n3_571_822.accept 3 ⟨⟨10240000000,20480000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_571_695 done_f3_702_822 (by decide +kernel)
theorem done_n3_283_822 : n3_283_822.accept 3 ⟨⟨10240000000,20480000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_283_563 done_n3_571_822 (by decide +kernel)
theorem done_n3_831_1078 : n3_831_1078.accept 3 ⟨⟨10240000000,20480000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_831_951 done_f3_958_1078 (by decide +kernel)
theorem done_n3_1086_1333 : n3_1086_1333.accept 3 ⟨⟨10240000000,20480000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1086_1206 done_f3_1213_1333 (by decide +kernel)
theorem done_n3_831_1333 : n3_831_1333.accept 3 ⟨⟨10240000000,20480000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_831_1078 done_n3_1086_1333 (by decide +kernel)
theorem done_n3_283_1333 : n3_283_1333.accept 3 ⟨⟨10240000000,20480000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_283_822 done_n3_831_1333 (by decide +kernel)
theorem done_n3_1343_1590 : n3_1343_1590.accept 3 ⟨⟨10240000000,20480000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1343_1463 done_f3_1470_1590 (by decide +kernel)
theorem done_n3_1598_1849 : n3_1598_1849.accept 3 ⟨⟨10240000000,20480000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1598_1718 done_f3_1725_1849 (by decide +kernel)
theorem done_n3_1343_1849 : n3_1343_1849.accept 3 ⟨⟨10240000000,20480000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_1343_1590 done_n3_1598_1849 (by decide +kernel)
theorem done_n3_1858_2101 : n3_1858_2101.accept 3 ⟨⟨10240000000,20480000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1858_1984 done_f3_1991_2101 (by decide +kernel)
theorem done_n3_1858_2218 : n3_1858_2218.accept 3 ⟨⟨10240000000,20480000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_1858_2101 done_f3_2108_2218 (by decide +kernel)
theorem done_n3_1343_2218 : n3_1343_2218.accept 3 ⟨⟨10240000000,20480000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_1343_1849 done_n3_1858_2218 (by decide +kernel)
theorem done_n3_283_2218 : n3_283_2218.accept 3 ⟨⟨10240000000,20480000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_283_1333 done_n3_1343_2218 (by decide +kernel)
theorem done_n3_7_2218 : n3_7_2218.accept 3 ⟨⟨0,20480000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_7_271 done_n3_283_2218 (by decide +kernel)
theorem done_n3_2349_2592 : n3_2349_2592.accept 3 ⟨⟨20480000000,40960000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2349_2511 done_f3_2517_2592 (by decide +kernel)
theorem done_n3_2229_2592 : n3_2229_2592.accept 3 ⟨⟨20480000000,40960000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2229_2341 done_n3_2349_2592 (by decide +kernel)
theorem done_n3_2601_2861 : n3_2601_2861.accept 3 ⟨⟨20480000000,30720000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2601_2756 done_f3_2762_2861 (by decide +kernel)
theorem done_n3_2999_3262 : n3_2999_3262.accept 3 ⟨⟨30720000000,40960000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2999_3109 done_f3_3115_3262 (by decide +kernel)
theorem done_n3_2868_3262 : n3_2868_3262.accept 3 ⟨⟨30720000000,40960000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2868_2991 done_n3_2999_3262 (by decide +kernel)
theorem done_n3_2601_3262 : n3_2601_3262.accept 3 ⟨⟨20480000000,40960000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_2601_2861 done_n3_2868_3262 (by decide +kernel)
theorem done_n3_3454_3672 : n3_3454_3672.accept 3 ⟨⟨30720000000,40960000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3454_3535 done_f3_3542_3672 (by decide +kernel)
theorem done_n3_3454_3825 : n3_3454_3825.accept 3 ⟨⟨30720000000,40960000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_3454_3672 done_f3_3679_3825 (by decide +kernel)
theorem done_n3_3271_3825 : n3_3271_3825.accept 3 ⟨⟨20480000000,40960000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3271_3446 done_n3_3454_3825 (by decide +kernel)
theorem done_n3_2601_3825 : n3_2601_3825.accept 3 ⟨⟨20480000000,40960000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_2601_3262 done_n3_3271_3825 (by decide +kernel)
theorem done_n3_2229_3825 : n3_2229_3825.accept 3 ⟨⟨20480000000,40960000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_2229_2592 done_n3_2601_3825 (by decide +kernel)
theorem done_n3_3968_4164 : n3_3968_4164.accept 3 ⟨⟨30720000000,40960000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3968_4099 done_f3_4105_4164 (by decide +kernel)
theorem done_n3_3835_4164 : n3_3835_4164.accept 3 ⟨⟨20480000000,40960000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3835_3961 done_n3_3968_4164 (by decide +kernel)
theorem done_n3_4172_4437 : n3_4172_4437.accept 3 ⟨⟨20480000000,40960000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4172_4292 done_f3_4299_4437 (by decide +kernel)
theorem done_n3_3835_4437 : n3_3835_4437.accept 3 ⟨⟨20480000000,40960000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_3835_4164 done_n3_4172_4437 (by decide +kernel)
theorem done_n3_4446_4709 : n3_4446_4709.accept 3 ⟨⟨20480000000,40960000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4446_4566 done_f3_4573_4709 (by decide +kernel)
theorem done_n3_4717_4994 : n3_4717_4994.accept 3 ⟨⟨20480000000,40960000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4717_4837 done_f3_4844_4994 (by decide +kernel)
theorem done_n3_4446_4994 : n3_4446_4994.accept 3 ⟨⟨20480000000,40960000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_4446_4709 done_n3_4717_4994 (by decide +kernel)
theorem done_n3_3835_4994 : n3_3835_4994.accept 3 ⟨⟨20480000000,40960000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_3835_4437 done_n3_4446_4994 (by decide +kernel)
theorem done_n3_2229_4994 : n3_2229_4994.accept 3 ⟨⟨20480000000,40960000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_2229_3825 done_n3_3835_4994 (by decide +kernel)
theorem done_n3_5005_5254 : n3_5005_5254.accept 3 ⟨⟨20480000000,40960000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5005_5125 done_f3_5132_5254 (by decide +kernel)
theorem done_n3_5262_5495 : n3_5262_5495.accept 3 ⟨⟨20480000000,40960000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5262_5374 done_f3_5381_5495 (by decide +kernel)
theorem done_n3_5005_5495 : n3_5005_5495.accept 3 ⟨⟨20480000000,40960000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_5005_5254 done_n3_5262_5495 (by decide +kernel)
theorem done_n3_5504_5743 : n3_5504_5743.accept 3 ⟨⟨20480000000,40960000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5504_5624 done_f3_5631_5743 (by decide +kernel)
theorem done_n3_5751_5950 : n3_5751_5950.accept 3 ⟨⟨20480000000,40960000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5751_5861 done_f3_5868_5950 (by decide +kernel)
theorem done_n3_5504_5950 : n3_5504_5950.accept 3 ⟨⟨20480000000,40960000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_5504_5743 done_n3_5751_5950 (by decide +kernel)
theorem done_n3_5005_5950 : n3_5005_5950.accept 3 ⟨⟨20480000000,40960000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_5005_5495 done_n3_5504_5950 (by decide +kernel)
theorem done_n3_5960_6284 : n3_5960_6284.accept 3 ⟨⟨20480000000,40960000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5960_6139 done_f3_6147_6284 (by decide +kernel)
theorem done_n3_5960_6437 : n3_5960_6437.accept 3 ⟨⟨20480000000,40960000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_5960_6284 done_f3_6292_6437 (by decide +kernel)
theorem done_n3_5005_6437 : n3_5005_6437.accept 3 ⟨⟨20480000000,40960000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_5005_5950 done_n3_5960_6437 (by decide +kernel)
theorem done_n3_2229_6437 : n3_2229_6437.accept 3 ⟨⟨20480000000,40960000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_2229_4994 done_n3_5005_6437 (by decide +kernel)
theorem done_n3_7_6437 : n3_7_6437.accept 3 ⟨⟨0,40960000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_7_2218 done_n3_2229_6437 (by decide +kernel)
theorem done_n3_6449_6697 : n3_6449_6697.accept 3 ⟨⟨40960000000,81920000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6449_6556 done_f3_6563_6697 (by decide +kernel)
theorem done_n3_6707_6917 : n3_6707_6917.accept 3 ⟨⟨40960000000,51200000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6707_6762 done_f3_6769_6917 (by decide +kernel)
theorem done_n3_6707_7080 : n3_6707_7080.accept 3 ⟨⟨40960000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_6707_6917 done_f3_6923_7080 (by decide +kernel)
theorem done_n3_7091_7343 : n3_7091_7343.accept 3 ⟨⟨40960000000,46080000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7091_7186 done_f3_7192_7343 (by decide +kernel)
theorem done_n3_7091_7402 : n3_7091_7402.accept 3 ⟨⟨40960000000,46080000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_7091_7343 done_f3_7348_7402 (by decide +kernel)
theorem done_n3_7091_7559 : n3_7091_7559.accept 3 ⟨⟨40960000000,51200000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_7091_7402 done_f3_7407_7559 (by decide +kernel)
theorem done_n3_7567_7850 : n3_7567_7850.accept 3 ⟨⟨40960000000,51200000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7567_7683 done_f3_7690_7850 (by decide +kernel)
theorem done_n3_7091_7850 : n3_7091_7850.accept 3 ⟨⟨40960000000,51200000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_7091_7559 done_n3_7567_7850 (by decide +kernel)
theorem done_n3_7923_8137 : n3_7923_8137.accept 3 ⟨⟨51200000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7923_8062 done_f3_8067_8137 (by decide +kernel)
theorem done_n3_7857_8137 : n3_7857_8137.accept 3 ⟨⟨51200000000,61440000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7857_7914 done_n3_7923_8137 (by decide +kernel)
theorem done_n3_7091_8137 : n3_7091_8137.accept 3 ⟨⟨40960000000,61440000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_7091_7850 done_n3_7857_8137 (by decide +kernel)
theorem done_n3_6707_8137 : n3_6707_8137.accept 3 ⟨⟨40960000000,61440000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_6707_7080 done_n3_7091_8137 (by decide +kernel)
theorem done_n3_8267_8578 : n3_8267_8578.accept 3 ⟨⟨61440000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8267_8441 done_f3_8448_8578 (by decide +kernel)
theorem done_n3_8145_8578 : n3_8145_8578.accept 3 ⟨⟨61440000000,81920000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_8145_8259 done_n3_8267_8578 (by decide +kernel)
theorem done_n3_6707_8578 : n3_6707_8578.accept 3 ⟨⟨40960000000,81920000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_6707_8137 done_n3_8145_8578 (by decide +kernel)
theorem done_n3_6449_8578 : n3_6449_8578.accept 3 ⟨⟨40960000000,81920000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_6449_6697 done_n3_6707_8578 (by decide +kernel)
theorem done_n3_8590_8820 : n3_8590_8820.accept 3 ⟨⟨40960000000,51200000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8590_8695 done_f3_8702_8820 (by decide +kernel)
theorem done_n3_8590_9011 : n3_8590_9011.accept 3 ⟨⟨40960000000,51200000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_8590_8820 done_f3_8828_9011 (by decide +kernel)
theorem done_n3_9020_9241 : n3_9020_9241.accept 3 ⟨⟨51200000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9020_9144 done_f3_9151_9241 (by decide +kernel)
theorem done_n3_9020_9418 : n3_9020_9418.accept 3 ⟨⟨51200000000,61440000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_9020_9241 done_f3_9249_9418 (by decide +kernel)
theorem done_n3_8590_9418 : n3_8590_9418.accept 3 ⟨⟨40960000000,61440000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_8590_9011 done_n3_9020_9418 (by decide +kernel)
theorem done_n3_9427_9772 : n3_9427_9772.accept 3 ⟨⟨40960000000,51200000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9427_9601 done_f3_9607_9772 (by decide +kernel)
theorem done_n3_9781_10049 : n3_9781_10049.accept 3 ⟨⟨51200000000,61440000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9781_9918 done_f3_9926_10049 (by decide +kernel)
theorem done_n3_9427_10049 : n3_9427_10049.accept 3 ⟨⟨40960000000,61440000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_9427_9772 done_n3_9781_10049 (by decide +kernel)
theorem done_n3_8590_10049 : n3_8590_10049.accept 3 ⟨⟨40960000000,61440000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_8590_9418 done_n3_9427_10049 (by decide +kernel)
theorem done_n3_10059_10321 : n3_10059_10321.accept 3 ⟨⟨61440000000,81920000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10059_10238 done_f3_10244_10321 (by decide +kernel)
theorem done_n3_10330_10597 : n3_10330_10597.accept 3 ⟨⟨61440000000,71680000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10330_10440 done_f3_10448_10597 (by decide +kernel)
theorem done_n3_10773_11044 : n3_10773_11044.accept 3 ⟨⟨76800000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10773_10877 done_f3_10883_11044 (by decide +kernel)
theorem done_n3_10704_11044 : n3_10704_11044.accept 3 ⟨⟨71680000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10704_10767 done_n3_10773_11044 (by decide +kernel)
theorem done_n3_10605_11044 : n3_10605_11044.accept 3 ⟨⟨71680000000,81920000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10605_10697 done_n3_10704_11044 (by decide +kernel)
theorem done_n3_10330_11044 : n3_10330_11044.accept 3 ⟨⟨61440000000,81920000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_10330_10597 done_n3_10605_11044 (by decide +kernel)
theorem done_n3_10059_11044 : n3_10059_11044.accept 3 ⟨⟨61440000000,81920000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_10059_10321 done_n3_10330_11044 (by decide +kernel)
theorem done_n3_8590_11044 : n3_8590_11044.accept 3 ⟨⟨40960000000,81920000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_8590_10049 done_n3_10059_11044 (by decide +kernel)
theorem done_n3_11055_11262 : n3_11055_11262.accept 3 ⟨⟨40960000000,51200000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11055_11155 done_f3_11161_11262 (by decide +kernel)
theorem done_n3_11269_11455 : n3_11269_11455.accept 3 ⟨⟨51200000000,61440000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11269_11366 done_f3_11372_11455 (by decide +kernel)
theorem done_n3_11055_11455 : n3_11055_11455.accept 3 ⟨⟨40960000000,61440000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_11055_11262 done_n3_11269_11455 (by decide +kernel)
theorem done_n3_11463_11657 : n3_11463_11657.accept 3 ⟨⟨40960000000,51200000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11463_11564 done_f3_11570_11657 (by decide +kernel)
theorem done_n3_11463_11836 : n3_11463_11836.accept 3 ⟨⟨40960000000,61440000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_11463_11657 done_f3_11664_11836 (by decide +kernel)
theorem done_n3_11055_11836 : n3_11055_11836.accept 3 ⟨⟨40960000000,61440000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_11055_11455 done_n3_11463_11836 (by decide +kernel)
theorem done_n3_11845_12141 : n3_11845_12141.accept 3 ⟨⟨61440000000,71680000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11845_11996 done_f3_12003_12141 (by decide +kernel)
theorem done_n3_12148_12335 : n3_12148_12335.accept 3 ⟨⟨71680000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12148_12230 done_f3_12237_12335 (by decide +kernel)
theorem done_n3_12148_12492 : n3_12148_12492.accept 3 ⟨⟨71680000000,81920000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_12148_12335 done_f3_12343_12492 (by decide +kernel)
theorem done_n3_11845_12492 : n3_11845_12492.accept 3 ⟨⟨61440000000,81920000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_11845_12141 done_n3_12148_12492 (by decide +kernel)
theorem done_n3_12501_12688 : n3_12501_12688.accept 3 ⟨⟨61440000000,71680000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12501_12613 done_f3_12619_12688 (by decide +kernel)
theorem done_n3_12501_12857 : n3_12501_12857.accept 3 ⟨⟨61440000000,81920000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_12501_12688 done_f3_12696_12857 (by decide +kernel)
theorem done_n3_11845_12857 : n3_11845_12857.accept 3 ⟨⟨61440000000,81920000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_11845_12492 done_n3_12501_12857 (by decide +kernel)
theorem done_n3_11055_12857 : n3_11055_12857.accept 3 ⟨⟨40960000000,81920000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_11055_11836 done_n3_11845_12857 (by decide +kernel)
theorem done_n3_8590_12857 : n3_8590_12857.accept 3 ⟨⟨40960000000,81920000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_8590_11044 done_n3_11055_12857 (by decide +kernel)
theorem done_n3_6449_12857 : n3_6449_12857.accept 3 ⟨⟨40960000000,81920000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_6449_8578 done_n3_8590_12857 (by decide +kernel)
theorem done_n3_12869_13176 : n3_12869_13176.accept 3 ⟨⟨40960000000,61440000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12869_12993 done_f3_13001_13176 (by decide +kernel)
theorem done_n3_13184_13415 : n3_13184_13415.accept 3 ⟨⟨40960000000,61440000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13184_13298 done_f3_13305_13415 (by decide +kernel)
theorem done_n3_12869_13415 : n3_12869_13415.accept 3 ⟨⟨40960000000,61440000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_12869_13176 done_n3_13184_13415 (by decide +kernel)
theorem done_n3_13424_13645 : n3_13424_13645.accept 3 ⟨⟨61440000000,81920000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13424_13534 done_f3_13541_13645 (by decide +kernel)
theorem done_n3_13424_13822 : n3_13424_13822.accept 3 ⟨⟨61440000000,81920000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_13424_13645 done_f3_13653_13822 (by decide +kernel)
theorem done_n3_12869_13822 : n3_12869_13822.accept 3 ⟨⟨40960000000,81920000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_12869_13415 done_n3_13424_13822 (by decide +kernel)
theorem done_n3_13832_14031 : n3_13832_14031.accept 3 ⟨⟨40960000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13832_13944 done_f3_13951_14031 (by decide +kernel)
theorem done_n3_13832_14142 : n3_13832_14142.accept 3 ⟨⟨40960000000,61440000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_13832_14031 done_f3_14038_14142 (by decide +kernel)
theorem done_n3_14149_14341 : n3_14149_14341.accept 3 ⟨⟨61440000000,81920000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_14149_14234 done_f3_14240_14341 (by decide +kernel)
theorem done_n3_13832_14341 : n3_13832_14341.accept 3 ⟨⟨40960000000,81920000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_13832_14142 done_n3_14149_14341 (by decide +kernel)
theorem done_n3_12869_14341 : n3_12869_14341.accept 3 ⟨⟨40960000000,81920000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_12869_13822 done_n3_13832_14341 (by decide +kernel)
theorem done_n3_14350_14603 : n3_14350_14603.accept 3 ⟨⟨40960000000,81920000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14350_14470 done_f3_14477_14603 (by decide +kernel)
theorem done_n3_14350_14794 : n3_14350_14794.accept 3 ⟨⟨40960000000,81920000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_14350_14603 done_f3_14611_14794 (by decide +kernel)
theorem done_n3_12869_14794 : n3_12869_14794.accept 3 ⟨⟨40960000000,81920000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_12869_14341 done_n3_14350_14794 (by decide +kernel)
theorem done_n3_6449_14794 : n3_6449_14794.accept 3 ⟨⟨40960000000,81920000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_6449_12857 done_n3_12869_14794 (by decide +kernel)
theorem done_n3_7_14794 : n3_7_14794.accept 3 ⟨⟨0,81920000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_7_6437 done_n3_6449_14794 (by decide +kernel)
theorem done_n3_15139_15329 : n3_15139_15329.accept 3 ⟨⟨122880000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15139_15254 done_f3_15262_15329 (by decide +kernel)
theorem done_n3_15139_15366 : n3_15139_15366.accept 3 ⟨⟨122880000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_15139_15329 done_f3_15337_15366 (by decide +kernel)
theorem done_n3_14950_15366 : n3_14950_15366.accept 3 ⟨⟨122880000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_14950_15133 done_n3_15139_15366 (by decide +kernel)
theorem done_n3_14805_15366 : n3_14805_15366.accept 3 ⟨⟨81920000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14805_14943 done_n3_14950_15366 (by decide +kernel)
theorem done_n3_15375_15663 : n3_15375_15663.accept 3 ⟨⟨81920000000,102400000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15375_15560 done_f3_15567_15663 (by decide +kernel)
theorem done_n3_15670_16014 : n3_15670_16014.accept 3 ⟨⟨102400000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15670_15823 done_f3_15830_16014 (by decide +kernel)
theorem done_n3_15375_16014 : n3_15375_16014.accept 3 ⟨⟨81920000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_15375_15663 done_n3_15670_16014 (by decide +kernel)
theorem done_n3_16023_16257 : n3_16023_16257.accept 3 ⟨⟨122880000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16023_16154 done_f3_16160_16257 (by decide +kernel)
theorem done_n3_15375_16257 : n3_15375_16257.accept 3 ⟨⟨81920000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_15375_16014 done_n3_16023_16257 (by decide +kernel)
theorem done_n3_14805_16257 : n3_14805_16257.accept 3 ⟨⟨81920000000,163840000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_14805_15366 done_n3_15375_16257 (by decide +kernel)
theorem done_n3_16392_16624 : n3_16392_16624.accept 3 ⟨⟨81920000000,92160000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16392_16453 done_f3_16460_16624 (by decide +kernel)
theorem done_n3_16392_16719 : n3_16392_16719.accept 3 ⟨⟨81920000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_16392_16624 done_f3_16631_16719 (by decide +kernel)
theorem done_n3_16267_16719 : n3_16267_16719.accept 3 ⟨⟨81920000000,102400000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16267_16384 done_n3_16392_16719 (by decide +kernel)
theorem done_n3_16267_16870 : n3_16267_16870.accept 3 ⟨⟨81920000000,122880000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_16267_16719 done_f3_16726_16870 (by decide +kernel)
theorem done_n3_16883_17182 : n3_16883_17182.accept 3 ⟨⟨81920000000,92160000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16883_17027 done_f3_17035_17182 (by decide +kernel)
theorem done_n3_17252_17443 : n3_17252_17443.accept 3 ⟨⟨92160000000,102400000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17252_17428 done_p3_17432 (by decide +kernel)
theorem done_n3_17190_17443 : n3_17190_17443.accept 3 ⟨⟨92160000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17190_17244 done_n3_17252_17443 (by decide +kernel)
theorem done_n3_16883_17443 : n3_16883_17443.accept 3 ⟨⟨81920000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_16883_17182 done_n3_17190_17443 (by decide +kernel)
theorem done_n3_17451_17676 : n3_17451_17676.accept 3 ⟨⟨81920000000,102400000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17451_17601 done_f3_17608_17676 (by decide +kernel)
theorem done_n3_16883_17676 : n3_16883_17676.accept 3 ⟨⟨81920000000,102400000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_16883_17443 done_n3_17451_17676 (by decide +kernel)
theorem done_n3_17683_17883 : n3_17683_17883.accept 3 ⟨⟨102400000000,122880000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17683_17760 done_f3_17767_17883 (by decide +kernel)
theorem done_n3_16883_17883 : n3_16883_17883.accept 3 ⟨⟨81920000000,122880000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_16883_17676 done_n3_17683_17883 (by decide +kernel)
theorem done_n3_16267_17883 : n3_16267_17883.accept 3 ⟨⟨81920000000,122880000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_16267_16870 done_n3_16883_17883 (by decide +kernel)
theorem done_n3_18022_18214 : n3_18022_18214.accept 3 ⟨⟨143360000000,163840000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18022_18199 done_p3_18204 (by decide +kernel)
theorem done_n3_18022_18243 : n3_18022_18243.accept 3 ⟨⟨143360000000,163840000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_18022_18214 done_f3_18219_18243 (by decide +kernel)
theorem done_n3_17891_18243 : n3_17891_18243.accept 3 ⟨⟨122880000000,163840000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17891_18010 done_n3_18022_18243 (by decide +kernel)
theorem done_n3_18560_18781 : n3_18560_18781.accept 3 ⟨⟨133120000000,143360000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18560_18650 done_f3_18658_18781 (by decide +kernel)
theorem done_n3_18417_18781 : n3_18417_18781.accept 3 ⟨⟨122880000000,143360000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18417_18552 done_n3_18560_18781 (by decide +kernel)
theorem done_n3_18252_18781 : n3_18252_18781.accept 3 ⟨⟨122880000000,143360000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18252_18410 done_n3_18417_18781 (by decide +kernel)
theorem done_n3_18252_18900 : n3_18252_18900.accept 3 ⟨⟨122880000000,163840000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_18252_18781 done_f3_18788_18900 (by decide +kernel)
theorem done_n3_17891_18900 : n3_17891_18900.accept 3 ⟨⟨122880000000,163840000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_17891_18243 done_n3_18252_18900 (by decide +kernel)
theorem done_n3_16267_18900 : n3_16267_18900.accept 3 ⟨⟨81920000000,163840000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_16267_17883 done_n3_17891_18900 (by decide +kernel)
theorem done_n3_14805_18900 : n3_14805_18900.accept 3 ⟨⟨81920000000,163840000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_14805_16257 done_n3_16267_18900 (by decide +kernel)
theorem done_n3_18913_19229 : n3_18913_19229.accept 3 ⟨⟨81920000000,102400000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18913_19088 done_f3_19094_19229 (by decide +kernel)
theorem done_n3_19236_19466 : n3_19236_19466.accept 3 ⟨⟨102400000000,122880000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19236_19351 done_f3_19357_19466 (by decide +kernel)
theorem done_n3_18913_19466 : n3_18913_19466.accept 3 ⟨⟨81920000000,122880000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_18913_19229 done_n3_19236_19466 (by decide +kernel)
theorem done_n3_19476_19712 : n3_19476_19712.accept 3 ⟨⟨81920000000,102400000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19476_19595 done_f3_19601_19712 (by decide +kernel)
theorem done_n3_19476_19887 : n3_19476_19887.accept 3 ⟨⟨81920000000,122880000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_19476_19712 done_f3_19720_19887 (by decide +kernel)
theorem done_n3_18913_19887 : n3_18913_19887.accept 3 ⟨⟨81920000000,122880000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_18913_19466 done_n3_19476_19887 (by decide +kernel)
theorem done_n3_19897_20167 : n3_19897_20167.accept 3 ⟨⟨122880000000,143360000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19897_20016 done_f3_20024_20167 (by decide +kernel)
theorem done_n3_20175_20399 : n3_20175_20399.accept 3 ⟨⟨122880000000,133120000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20175_20340 done_f3_20345_20399 (by decide +kernel)
theorem done_n3_20175_20506 : n3_20175_20506.accept 3 ⟨⟨122880000000,143360000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_20175_20399 done_f3_20406_20506 (by decide +kernel)
theorem done_n3_19897_20506 : n3_19897_20506.accept 3 ⟨⟨122880000000,143360000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_19897_20167 done_n3_20175_20506 (by decide +kernel)
theorem done_n3_19897_20565 : n3_19897_20565.accept 3 ⟨⟨122880000000,163840000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_19897_20506 done_f3_20513_20565 (by decide +kernel)
theorem done_n3_20574_20785 : n3_20574_20785.accept 3 ⟨⟨122880000000,143360000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20574_20688 done_f3_20694_20785 (by decide +kernel)
theorem done_n3_20574_20858 : n3_20574_20858.accept 3 ⟨⟨122880000000,163840000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_20574_20785 done_f3_20792_20858 (by decide +kernel)
theorem done_n3_19897_20858 : n3_19897_20858.accept 3 ⟨⟨122880000000,163840000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_19897_20565 done_n3_20574_20858 (by decide +kernel)
theorem done_n3_18913_20858 : n3_18913_20858.accept 3 ⟨⟨81920000000,163840000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_18913_19887 done_n3_19897_20858 (by decide +kernel)
theorem done_n3_20868_21151 : n3_20868_21151.accept 3 ⟨⟨81920000000,122880000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20868_21034 done_f3_21041_21151 (by decide +kernel)
theorem done_n3_20868_21298 : n3_20868_21298.accept 3 ⟨⟨81920000000,122880000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_20868_21151 done_f3_21158_21298 (by decide +kernel)
theorem done_n3_21307_21518 : n3_21307_21518.accept 3 ⟨⟨122880000000,163840000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_21307_21477 done_f3_21482_21518 (by decide +kernel)
theorem done_n3_21307_21689 : n3_21307_21689.accept 3 ⟨⟨122880000000,163840000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_21307_21518 done_f3_21526_21689 (by decide +kernel)
theorem done_n3_20868_21689 : n3_20868_21689.accept 3 ⟨⟨81920000000,163840000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_20868_21298 done_n3_21307_21689 (by decide +kernel)
theorem done_n3_18913_21689 : n3_18913_21689.accept 3 ⟨⟨81920000000,163840000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_18913_20858 done_n3_20868_21689 (by decide +kernel)
theorem done_n3_14805_21689 : n3_14805_21689.accept 3 ⟨⟨81920000000,163840000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n3_14805_18900 done_n3_18913_21689 (by decide +kernel)
theorem done_n3_7_21689 : n3_7_21689.accept 3 ⟨⟨0,163840000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n3_7_14794 done_n3_14805_21689 (by decide +kernel)
theorem agreed3 : row3.accept 3 initialBox=true := done_n3_7_21689

end OnlineRTSP.Enclose.Scroll
