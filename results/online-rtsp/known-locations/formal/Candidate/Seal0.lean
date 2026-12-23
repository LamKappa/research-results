import Candidate.PricingSheet0
import Candidate.Tab0_000
import Candidate.Tab0_001
import Candidate.Tab0_002
import Candidate.Tab0_003
import Candidate.Tab0_004
import Candidate.Tab0_005
import Candidate.Tab0_006
import Candidate.Tab0_007
import Candidate.Tab0_008
import Candidate.Tab0_009
import Candidate.Tab0_010
import Candidate.Tab0_011
import Candidate.Tab0_012
import Candidate.Tab0_013
import Candidate.Tab0_014
import Candidate.Tab0_015
import Candidate.Tab0_016
import Candidate.Tab0_017
import Candidate.Tab0_018
import Candidate.Tab0_019
import Candidate.Tab0_020
import Candidate.Tab0_021
import Candidate.Tab0_022
import Candidate.Tab0_023
import Candidate.Tab0_024
import Candidate.Tab0_025
import Candidate.Tab0_026
import Candidate.Tab0_027
import Candidate.Tab0_028
import Candidate.Tab0_029
import Candidate.Tab0_030
import Candidate.Tab0_031
import Candidate.Tab0_032
import Candidate.Tab0_033
import Candidate.Tab0_034
import Candidate.Tab0_035
import Candidate.Tab0_036
import Candidate.Tab0_037
import Candidate.Tab0_038
import Candidate.Tab0_039
import Candidate.Tab0_040
import Candidate.Tab0_041
import Candidate.Tab0_042
import Candidate.Tab0_043
import Candidate.Tab0_044
import Candidate.Tab0_045
import Candidate.Tab0_046
import Candidate.Tab0_047
import Candidate.Tab0_048
import Candidate.Tab0_049
import Candidate.Tab0_050
import Candidate.Tab0_051
import Candidate.Tab0_052
import Candidate.Tab0_053
import Candidate.Tab0_054
import Candidate.Tab0_055
import Candidate.Tab0_056
import Candidate.Tab0_057
import Candidate.Tab0_058
import Candidate.Tab0_059
import Candidate.Tab0_060
import Candidate.Tab0_061
import Candidate.Tab0_062
import Candidate.Tab0_063
import Candidate.Tab0_064
import Candidate.Tab0_065
import Candidate.Tab0_066
import Candidate.Tab0_067
import Candidate.Tab0_068
import Candidate.Tab0_069
import Candidate.Tab0_070
import Candidate.Tab0_071
import Candidate.Tab0_072
import Candidate.Tab0_073
import Candidate.Tab0_074
import Candidate.Tab0_075
import Candidate.Tab0_076
import Candidate.Tab0_077
import Candidate.Tab0_078
import Candidate.Tab0_079
import Candidate.Tab0_080
import Candidate.Tab0_081
import Candidate.Tab0_082
import Candidate.Tab0_083
import Candidate.Tab0_084
import Candidate.Tab0_085
import Candidate.Tab0_086
import Candidate.Tab0_087
import Candidate.Tab0_088
import Candidate.Tab0_089
import Candidate.Tab0_090
import Candidate.Tab0_091
import Candidate.Tab0_092
import Candidate.Tab0_093
import Candidate.Tab0_094
import Candidate.Tab0_095
import Candidate.Tab0_096
import Candidate.Tab0_097
import Candidate.Tab0_098
import Candidate.Tab0_099
import Candidate.Tab0_100
import Candidate.Tab0_101
import Candidate.Tab0_102
import Candidate.Tab0_103
import Candidate.Tab0_104
import Candidate.Tab0_105
import Candidate.Tab0_106
import Candidate.Tab0_107
import Candidate.Tab0_108
import Candidate.Tab0_109
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_n0_17_340 : n0_17_340.accept 0 ⟨⟨5120000000,10240000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_17_181 done_f0_187_340 (by decide +kernel)
theorem done_n0_17_487 : n0_17_487.accept 0 ⟨⟨5120000000,10240000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_17_340 done_f0_347_487 (by decide +kernel)
theorem done_n0_7_487 : n0_7_487.accept 0 ⟨⟨0,10240000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_7 done_n0_17_487 (by decide +kernel)
theorem done_n0_497_704 : n0_497_704.accept 0 ⟨⟨10240000000,20480000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_497_555 done_f0_562_704 (by decide +kernel)
theorem done_n0_711_905 : n0_711_905.accept 0 ⟨⟨10240000000,20480000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_711_826 done_f0_832_905 (by decide +kernel)
theorem done_n0_497_905 : n0_497_905.accept 0 ⟨⟨10240000000,20480000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_497_704 done_n0_711_905 (by decide +kernel)
theorem done_n0_913_1160 : n0_913_1160.accept 0 ⟨⟨10240000000,20480000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_913_1033 done_f0_1040_1160 (by decide +kernel)
theorem done_n0_497_1160 : n0_497_1160.accept 0 ⟨⟨10240000000,20480000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_497_905 done_n0_913_1160 (by decide +kernel)
theorem done_n0_1169_1414 : n0_1169_1414.accept 0 ⟨⟨10240000000,20480000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1169_1289 done_f0_1296_1414 (by decide +kernel)
theorem done_n0_1169_1599 : n0_1169_1599.accept 0 ⟨⟨10240000000,20480000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_1169_1414 done_f0_1422_1599 (by decide +kernel)
theorem done_n0_497_1599 : n0_497_1599.accept 0 ⟨⟨10240000000,20480000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_497_1160 done_n0_1169_1599 (by decide +kernel)
theorem done_n0_1609_1895 : n0_1609_1895.accept 0 ⟨⟨10240000000,20480000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1609_1756 done_f0_1764_1895 (by decide +kernel)
theorem done_n0_1609_2048 : n0_1609_2048.accept 0 ⟨⟨10240000000,20480000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_1609_1895 done_f0_1902_2048 (by decide +kernel)
theorem done_n0_497_2048 : n0_497_2048.accept 0 ⟨⟨10240000000,20480000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_497_1599 done_n0_1609_2048 (by decide +kernel)
theorem done_n0_7_2048 : n0_7_2048.accept 0 ⟨⟨0,20480000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_7_487 done_n0_497_2048 (by decide +kernel)
theorem done_n0_2059_2259 : n0_2059_2259.accept 0 ⟨⟨20480000000,40960000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_2059_2134 done_f0_2141_2259 (by decide +kernel)
theorem done_n0_2269_2478 : n0_2269_2478.accept 0 ⟨⟨20480000000,30720000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2269_2349 done_f0_2356_2478 (by decide +kernel)
theorem done_n0_2269_2587 : n0_2269_2587.accept 0 ⟨⟨20480000000,30720000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_2269_2478 done_f0_2484_2587 (by decide +kernel)
theorem done_n0_2759_3004 : n0_2759_3004.accept 0 ⟨⟨30720000000,40960000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2759_2871 done_f0_2879_3004 (by decide +kernel)
theorem done_n0_2594_3004 : n0_2594_3004.accept 0 ⟨⟨30720000000,40960000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_2594_2751 done_n0_2759_3004 (by decide +kernel)
theorem done_n0_2269_3004 : n0_2269_3004.accept 0 ⟨⟨20480000000,40960000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_2269_2587 done_n0_2594_3004 (by decide +kernel)
theorem done_n0_2059_3004 : n0_2059_3004.accept 0 ⟨⟨20480000000,40960000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_2059_2259 done_n0_2269_3004 (by decide +kernel)
theorem done_n0_3153_3416 : n0_3153_3416.accept 0 ⟨⟨30720000000,40960000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3153_3329 done_f0_3335_3416 (by decide +kernel)
theorem done_n0_3013_3416 : n0_3013_3416.accept 0 ⟨⟨20480000000,40960000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3013_3145 done_n0_3153_3416 (by decide +kernel)
theorem done_n0_3424_3653 : n0_3424_3653.accept 0 ⟨⟨20480000000,40960000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3424_3544 done_f0_3551_3653 (by decide +kernel)
theorem done_n0_3013_3653 : n0_3013_3653.accept 0 ⟨⟨20480000000,40960000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_3013_3416 done_n0_3424_3653 (by decide +kernel)
theorem done_n0_2059_3653 : n0_2059_3653.accept 0 ⟨⟨20480000000,40960000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_2059_3004 done_n0_3013_3653 (by decide +kernel)
theorem done_n0_3663_3862 : n0_3663_3862.accept 0 ⟨⟨20480000000,40960000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3663_3767 done_f0_3774_3862 (by decide +kernel)
theorem done_n0_3663_4019 : n0_3663_4019.accept 0 ⟨⟨20480000000,40960000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_3663_3862 done_f0_3869_4019 (by decide +kernel)
theorem done_n0_3663_4196 : n0_3663_4196.accept 0 ⟨⟨20480000000,40960000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_3663_4019 done_f0_4027_4196 (by decide +kernel)
theorem done_n0_2059_4196 : n0_2059_4196.accept 0 ⟨⟨20480000000,40960000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_2059_3653 done_n0_3663_4196 (by decide +kernel)
theorem done_n0_4205_4428 : n0_4205_4428.accept 0 ⟨⟨20480000000,40960000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4205_4325 done_f0_4332_4428 (by decide +kernel)
theorem done_n0_4205_4539 : n0_4205_4539.accept 0 ⟨⟨20480000000,40960000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_4205_4428 done_f0_4436_4539 (by decide +kernel)
theorem done_n0_2059_4539 : n0_2059_4539.accept 0 ⟨⟨20480000000,40960000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_2059_4196 done_n0_4205_4539 (by decide +kernel)
theorem done_n0_7_4539 : n0_7_4539.accept 0 ⟨⟨0,40960000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_7_2048 done_n0_2059_4539 (by decide +kernel)
theorem done_n0_4551_4739 : n0_4551_4739.accept 0 ⟨⟨40960000000,61440000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4551_4628 done_f0_4634_4739 (by decide +kernel)
theorem done_n0_4746_4938 : n0_4746_4938.accept 0 ⟨⟨61440000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4746_4845 done_f0_4852_4938 (by decide +kernel)
theorem done_n0_4551_4938 : n0_4551_4938.accept 0 ⟨⟨40960000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_4551_4739 done_n0_4746_4938 (by decide +kernel)
theorem done_n0_4946_5176 : n0_4946_5176.accept 0 ⟨⟨40960000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4946_5125 done_f0_5130_5176 (by decide +kernel)
theorem done_n0_4946_5239 : n0_4946_5239.accept 0 ⟨⟨40960000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_4946_5176 done_f0_5182_5239 (by decide +kernel)
theorem done_n0_4551_5239 : n0_4551_5239.accept 0 ⟨⟨40960000000,81920000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_4551_4938 done_n0_4946_5239 (by decide +kernel)
theorem done_n0_5422_5622 : n0_5422_5622.accept 0 ⟨⟨46080000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_5422_5475 done_f0_5482_5622 (by decide +kernel)
theorem done_n0_5251_5622 : n0_5251_5622.accept 0 ⟨⟨40960000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5251_5415 done_n0_5422_5622 (by decide +kernel)
theorem done_n0_5710_5921 : n0_5710_5921.accept 0 ⟨⟨46080000000,51200000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_5710_5872 done_f0_5878_5921 (by decide +kernel)
theorem done_n0_5630_5921 : n0_5630_5921.accept 0 ⟨⟨40960000000,51200000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5630_5702 done_n0_5710_5921 (by decide +kernel)
theorem done_n0_5251_5921 : n0_5251_5921.accept 0 ⟨⟨40960000000,51200000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_5251_5622 done_n0_5630_5921 (by decide +kernel)
theorem done_n0_5930_6140 : n0_5930_6140.accept 0 ⟨⟨51200000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_5930_6047 done_f0_6056_6140 (by decide +kernel)
theorem done_n0_5251_6140 : n0_5251_6140.accept 0 ⟨⟨40960000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_5251_5921 done_n0_5930_6140 (by decide +kernel)
theorem done_n0_6148_6383 : n0_6148_6383.accept 0 ⟨⟨40960000000,61440000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6148_6254 done_f0_6261_6383 (by decide +kernel)
theorem done_n0_5251_6383 : n0_5251_6383.accept 0 ⟨⟨40960000000,61440000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_5251_6140 done_n0_6148_6383 (by decide +kernel)
theorem done_n0_6539_6736 : n0_6539_6736.accept 0 ⟨⟨61440000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6539_6657 done_f0_6664_6736 (by decide +kernel)
theorem done_n0_6392_6736 : n0_6392_6736.accept 0 ⟨⟨61440000000,81920000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6392_6531 done_n0_6539_6736 (by decide +kernel)
theorem done_n0_5251_6736 : n0_5251_6736.accept 0 ⟨⟨40960000000,81920000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_5251_6383 done_n0_6392_6736 (by decide +kernel)
theorem done_n0_4551_6736 : n0_4551_6736.accept 0 ⟨⟨40960000000,81920000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_4551_5239 done_n0_5251_6736 (by decide +kernel)
theorem done_n0_6746_6961 : n0_6746_6961.accept 0 ⟨⟨40960000000,61440000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6746_6884 done_f0_6890_6961 (by decide +kernel)
theorem done_n0_6969_7220 : n0_6969_7220.accept 0 ⟨⟨61440000000,81920000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6969_7107 done_f0_7114_7220 (by decide +kernel)
theorem done_n0_6746_7220 : n0_6746_7220.accept 0 ⟨⟨40960000000,81920000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_6746_6961 done_n0_6969_7220 (by decide +kernel)
theorem done_n0_7228_7485 : n0_7228_7485.accept 0 ⟨⟨40960000000,81920000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7228_7362 done_f0_7369_7485 (by decide +kernel)
theorem done_n0_6746_7485 : n0_6746_7485.accept 0 ⟨⟨40960000000,81920000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_6746_7220 done_n0_7228_7485 (by decide +kernel)
theorem done_n0_4551_7485 : n0_4551_7485.accept 0 ⟨⟨40960000000,81920000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_4551_6736 done_n0_6746_7485 (by decide +kernel)
theorem done_n0_7495_7773 : n0_7495_7773.accept 0 ⟨⟨40960000000,81920000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7495_7678 done_f0_7686_7773 (by decide +kernel)
theorem done_n0_7495_7898 : n0_7495_7898.accept 0 ⟨⟨40960000000,81920000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_7495_7773 done_f0_7780_7898 (by decide +kernel)
theorem done_n0_4551_7898 : n0_4551_7898.accept 0 ⟨⟨40960000000,81920000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_4551_7485 done_n0_7495_7898 (by decide +kernel)
theorem done_n0_7_7898 : n0_7_7898.accept 0 ⟨⟨0,81920000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_7_4539 done_n0_4551_7898 (by decide +kernel)
theorem done_n0_7910_8188 : n0_7910_8188.accept 0 ⟨⟨81920000000,102400000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7910_8003 done_f0_8008_8188 (by decide +kernel)
theorem done_n0_7910_8261 : n0_7910_8261.accept 0 ⟨⟨81920000000,102400000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_7910_8188 done_f0_8195_8261 (by decide +kernel)
theorem done_n0_8268_8469 : n0_8268_8469.accept 0 ⟨⟨102400000000,122880000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8268_8402 done_f0_8406_8469 (by decide +kernel)
theorem done_n0_8268_8538 : n0_8268_8538.accept 0 ⟨⟨102400000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_8268_8469 done_f0_8476_8538 (by decide +kernel)
theorem done_n0_7910_8538 : n0_7910_8538.accept 0 ⟨⟨81920000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_7910_8261 done_n0_8268_8538 (by decide +kernel)
theorem done_n0_7910_8639 : n0_7910_8639.accept 0 ⟨⟨81920000000,122880000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_7910_8538 done_f0_8545_8639 (by decide +kernel)
theorem done_n0_8730_8928 : n0_8730_8928.accept 0 ⟨⟨163520000000,163840000000⟩,⟨320000000,640000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8730_8841 done_f0_8847_8928 (by decide +kernel)
theorem done_n0_8725_8928 : n0_8725_8928.accept 0 ⟨⟨163200000000,163840000000⟩,⟨320000000,640000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8725 done_n0_8730_8928 (by decide +kernel)
theorem done_n0_8716_8928 : n0_8716_8928.accept 0 ⟨⟨163200000000,163840000000⟩,⟨0,640000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8716 done_n0_8725_8928 (by decide +kernel)
theorem done_n0_8713_8928 : n0_8713_8928.accept 0 ⟨⟨162560000000,163840000000⟩,⟨0,640000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8713 done_n0_8716_8928 (by decide +kernel)
theorem done_n0_8935_9127 : n0_8935_9127.accept 0 ⟨⟨163200000000,163840000000⟩,⟨640000000,1280000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8935_9046 done_f0_9052_9127 (by decide +kernel)
theorem done_n0_8930_9127 : n0_8930_9127.accept 0 ⟨⟨162560000000,163840000000⟩,⟨640000000,1280000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8930 done_n0_8935_9127 (by decide +kernel)
theorem done_n0_8713_9127 : n0_8713_9127.accept 0 ⟨⟨162560000000,163840000000⟩,⟨0,1280000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_8713_8928 done_n0_8930_9127 (by decide +kernel)
theorem done_n0_8710_9127 : n0_8710_9127.accept 0 ⟨⟨161280000000,163840000000⟩,⟨0,1280000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8710 done_n0_8713_9127 (by decide +kernel)
theorem done_n0_9134_9326 : n0_9134_9326.accept 0 ⟨⟨162560000000,163840000000⟩,⟨1280000000,2560000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9134_9243 done_f0_9249_9326 (by decide +kernel)
theorem done_n0_9129_9326 : n0_9129_9326.accept 0 ⟨⟨161280000000,163840000000⟩,⟨1280000000,2560000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9129 done_n0_9134_9326 (by decide +kernel)
theorem done_n0_8710_9326 : n0_8710_9326.accept 0 ⟨⟨161280000000,163840000000⟩,⟨0,2560000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_8710_9127 done_n0_9129_9326 (by decide +kernel)
theorem done_n0_8707_9326 : n0_8707_9326.accept 0 ⟨⟨158720000000,163840000000⟩,⟨0,2560000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8707 done_n0_8710_9326 (by decide +kernel)
theorem done_n0_9333_9525 : n0_9333_9525.accept 0 ⟨⟨161280000000,163840000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9333_9444 done_f0_9450_9525 (by decide +kernel)
theorem done_n0_9328_9525 : n0_9328_9525.accept 0 ⟨⟨158720000000,163840000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9328 done_n0_9333_9525 (by decide +kernel)
theorem done_n0_8707_9525 : n0_8707_9525.accept 0 ⟨⟨158720000000,163840000000⟩,⟨0,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_8707_9326 done_n0_9328_9525 (by decide +kernel)
theorem done_n0_8704_9525 : n0_8704_9525.accept 0 ⟨⟨153600000000,163840000000⟩,⟨0,5120000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8704 done_n0_8707_9525 (by decide +kernel)
theorem done_n0_9532_9754 : n0_9532_9754.accept 0 ⟨⟨158720000000,163840000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9532_9659 done_f0_9665_9754 (by decide +kernel)
theorem done_n0_9527_9754 : n0_9527_9754.accept 0 ⟨⟨153600000000,163840000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9527 done_n0_9532_9754 (by decide +kernel)
theorem done_n0_8704_9754 : n0_8704_9754.accept 0 ⟨⟨153600000000,163840000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_8704_9525 done_n0_9527_9754 (by decide +kernel)
theorem done_n0_8701_9754 : n0_8701_9754.accept 0 ⟨⟨143360000000,163840000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8701 done_n0_8704_9754 (by decide +kernel)
theorem done_n0_8701_9931 : n0_8701_9931.accept 0 ⟨⟨143360000000,163840000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_8701_9754 done_f0_9756_9931 (by decide +kernel)
theorem done_n0_8646_9931 : n0_8646_9931.accept 0 ⟨⟨122880000000,163840000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8646_8698 done_n0_8701_9931 (by decide +kernel)
theorem done_n0_9991_10183 : n0_9991_10183.accept 0 ⟨⟨143360000000,153600000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9991_10104 done_f0_10108_10183 (by decide +kernel)
theorem done_n0_9991_10190 : n0_9991_10190.accept 0 ⟨⟨143360000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_9991_10183 done_p0_10186 (by decide +kernel)
theorem done_n0_9939_10190 : n0_9939_10190.accept 0 ⟨⟨122880000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9939_9987 done_n0_9991_10190 (by decide +kernel)
theorem done_n0_8646_10190 : n0_8646_10190.accept 0 ⟨⟨122880000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_8646_9931 done_n0_9939_10190 (by decide +kernel)
theorem done_n0_7910_10190 : n0_7910_10190.accept 0 ⟨⟨81920000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_7910_8639 done_n0_8646_10190 (by decide +kernel)
theorem done_n0_10199_10426 : n0_10199_10426.accept 0 ⟨⟨81920000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10199_10337 done_f0_10343_10426 (by decide +kernel)
theorem done_n0_10199_10545 : n0_10199_10545.accept 0 ⟨⟨81920000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_10199_10426 done_f0_10433_10545 (by decide +kernel)
theorem done_n0_7910_10545 : n0_7910_10545.accept 0 ⟨⟨81920000000,163840000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_7910_10190 done_n0_10199_10545 (by decide +kernel)
theorem done_n0_10555_10792 : n0_10555_10792.accept 0 ⟨⟨81920000000,122880000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10555_10683 done_f0_10690_10792 (by decide +kernel)
theorem done_n0_10555_10899 : n0_10555_10899.accept 0 ⟨⟨81920000000,122880000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_10555_10792 done_f0_10800_10899 (by decide +kernel)
theorem done_n0_10908_11172 : n0_10908_11172.accept 0 ⟨⟨122880000000,163840000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10908_11007 done_f0_11013_11172 (by decide +kernel)
theorem done_n0_10555_11172 : n0_10555_11172.accept 0 ⟨⟨81920000000,163840000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_10555_10899 done_n0_10908_11172 (by decide +kernel)
theorem done_n0_7910_11172 : n0_7910_11172.accept 0 ⟨⟨81920000000,163840000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_7910_10545 done_n0_10555_11172 (by decide +kernel)
theorem done_n0_11181_11422 : n0_11181_11422.accept 0 ⟨⟨81920000000,163840000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_11181_11291 done_f0_11298_11422 (by decide +kernel)
theorem done_n0_11181_11541 : n0_11181_11541.accept 0 ⟨⟨81920000000,163840000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_11181_11422 done_f0_11430_11541 (by decide +kernel)
theorem done_n0_7910_11541 : n0_7910_11541.accept 0 ⟨⟨81920000000,163840000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n0_7910_11172 done_n0_11181_11541 (by decide +kernel)
theorem done_n0_7_11541 : n0_7_11541.accept 0 ⟨⟨0,163840000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n0_7_7898 done_n0_7910_11541 (by decide +kernel)
theorem agreed0 : row0.accept 0 initialBox=true := done_n0_7_11541

end OnlineRTSP.Enclose.Scroll
