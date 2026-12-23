import Candidate.PricingSheet2
import Candidate.Tab2_000
import Candidate.Tab2_001
import Candidate.Tab2_002
import Candidate.Tab2_003
import Candidate.Tab2_004
import Candidate.Tab2_005
import Candidate.Tab2_006
import Candidate.Tab2_007
import Candidate.Tab2_008
import Candidate.Tab2_009
import Candidate.Tab2_010
import Candidate.Tab2_011
import Candidate.Tab2_012
import Candidate.Tab2_013
import Candidate.Tab2_014
import Candidate.Tab2_015
import Candidate.Tab2_016
import Candidate.Tab2_017
import Candidate.Tab2_018
import Candidate.Tab2_019
import Candidate.Tab2_020
import Candidate.Tab2_021
import Candidate.Tab2_022
import Candidate.Tab2_023
import Candidate.Tab2_024
import Candidate.Tab2_025
import Candidate.Tab2_026
import Candidate.Tab2_027
import Candidate.Tab2_028
import Candidate.Tab2_029
import Candidate.Tab2_030
import Candidate.Tab2_031
import Candidate.Tab2_032
import Candidate.Tab2_033
import Candidate.Tab2_034
import Candidate.Tab2_035
import Candidate.Tab2_036
import Candidate.Tab2_037
import Candidate.Tab2_038
import Candidate.Tab2_039
import Candidate.Tab2_040
import Candidate.Tab2_041
import Candidate.Tab2_042
import Candidate.Tab2_043
import Candidate.Tab2_044
import Candidate.Tab2_045
import Candidate.Tab2_046
import Candidate.Tab2_047
import Candidate.Tab2_048
import Candidate.Tab2_049
import Candidate.Tab2_050
import Candidate.Tab2_051
import Candidate.Tab2_052
import Candidate.Tab2_053
import Candidate.Tab2_054
import Candidate.Tab2_055
import Candidate.Tab2_056
import Candidate.Tab2_057
import Candidate.Tab2_058
import Candidate.Tab2_059
import Candidate.Tab2_060
import Candidate.Tab2_061
import Candidate.Tab2_062
import Candidate.Tab2_063
import Candidate.Tab2_064
import Candidate.Tab2_065
import Candidate.Tab2_066
import Candidate.Tab2_067
import Candidate.Tab2_068
import Candidate.Tab2_069
import Candidate.Tab2_070
import Candidate.Tab2_071
import Candidate.Tab2_072
import Candidate.Tab2_073
import Candidate.Tab2_074
import Candidate.Tab2_075
import Candidate.Tab2_076
import Candidate.Tab2_077
import Candidate.Tab2_078
import Candidate.Tab2_079
import Candidate.Tab2_080
import Candidate.Tab2_081
import Candidate.Tab2_082
import Candidate.Tab2_083
import Candidate.Tab2_084
import Candidate.Tab2_085
import Candidate.Tab2_086
import Candidate.Tab2_087
import Candidate.Tab2_088
import Candidate.Tab2_089
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_n2_288_522 : n2_288_522.accept 2 ⟨⟨61440000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_288_335 done_f2_342_522 (by decide +kernel)
theorem done_n2_167_522 : n2_167_522.accept 2 ⟨⟨40960000000,81920000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_167_281 done_n2_288_522 (by decide +kernel)
theorem done_n2_588_881 : n2_588_881.accept 2 ⟨⟨61440000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_588_716 done_f2_724_881 (by decide +kernel)
theorem done_n2_527_881 : n2_527_881.accept 2 ⟨⟨40960000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_527_580 done_n2_588_881 (by decide +kernel)
theorem done_n2_167_881 : n2_167_881.accept 2 ⟨⟨40960000000,81920000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_167_522 done_n2_527_881 (by decide +kernel)
theorem done_n2_1195_1405 : n2_1195_1405.accept 2 ⟨⟨61440000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1195_1342 done_f2_1348_1405 (by decide +kernel)
theorem done_n2_1134_1405 : n2_1134_1405.accept 2 ⟨⟨61440000000,71680000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1134_1188 done_n2_1195_1405 (by decide +kernel)
theorem done_n2_1134_1470 : n2_1134_1470.accept 2 ⟨⟨61440000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_1134_1405 done_f2_1410_1470 (by decide +kernel)
theorem done_n2_1076_1470 : n2_1076_1470.accept 2 ⟨⟨61440000000,81920000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1076_1127 done_n2_1134_1470 (by decide +kernel)
theorem done_n2_887_1470 : n2_887_1470.accept 2 ⟨⟨40960000000,81920000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_887_1069 done_n2_1076_1470 (by decide +kernel)
theorem done_n2_167_1470 : n2_167_1470.accept 2 ⟨⟨40960000000,81920000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_167_881 done_n2_887_1470 (by decide +kernel)
theorem done_n2_1648_1912 : n2_1648_1912.accept 2 ⟨⟨61440000000,71680000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1648_1807 done_f2_1813_1912 (by decide +kernel)
theorem done_n2_1919_2107 : n2_1919_2107.accept 2 ⟨⟨71680000000,81920000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1919_2000 done_f2_2007_2107 (by decide +kernel)
theorem done_n2_1648_2107 : n2_1648_2107.accept 2 ⟨⟨61440000000,81920000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_1648_1912 done_n2_1919_2107 (by decide +kernel)
theorem done_n2_2243_2472 : n2_2243_2472.accept 2 ⟨⟨71680000000,81920000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2243_2359 done_f2_2366_2472 (by decide +kernel)
theorem done_n2_2115_2472 : n2_2115_2472.accept 2 ⟨⟨61440000000,81920000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2115_2235 done_n2_2243_2472 (by decide +kernel)
theorem done_n2_1648_2472 : n2_1648_2472.accept 2 ⟨⟨61440000000,81920000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_1648_2107 done_n2_2115_2472 (by decide +kernel)
theorem done_n2_1477_2472 : n2_1477_2472.accept 2 ⟨⟨40960000000,81920000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1477_1637 done_n2_1648_2472 (by decide +kernel)
theorem done_n2_2734_2944 : n2_2734_2944.accept 2 ⟨⟨71680000000,81920000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2734_2851 done_f2_2857_2944 (by decide +kernel)
theorem done_n2_2599_2944 : n2_2599_2944.accept 2 ⟨⟨61440000000,81920000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2599_2727 done_n2_2734_2944 (by decide +kernel)
theorem done_n2_2952_3163 : n2_2952_3163.accept 2 ⟨⟨61440000000,81920000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2952_3060 done_f2_3067_3163 (by decide +kernel)
theorem done_n2_2599_3163 : n2_2599_3163.accept 2 ⟨⟨61440000000,81920000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_2599_2944 done_n2_2952_3163 (by decide +kernel)
theorem done_n2_2478_3163 : n2_2478_3163.accept 2 ⟨⟨40960000000,81920000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2478_2590 done_n2_2599_3163 (by decide +kernel)
theorem done_n2_1477_3163 : n2_1477_3163.accept 2 ⟨⟨40960000000,81920000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_1477_2472 done_n2_2478_3163 (by decide +kernel)
theorem done_n2_167_3163 : n2_167_3163.accept 2 ⟨⟨40960000000,81920000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_167_1470 done_n2_1477_3163 (by decide +kernel)
theorem done_n2_3279_3542 : n2_3279_3542.accept 2 ⟨⟨61440000000,81920000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3279_3441 done_f2_3448_3542 (by decide +kernel)
theorem done_n2_3171_3542 : n2_3171_3542.accept 2 ⟨⟨40960000000,81920000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3171_3271 done_n2_3279_3542 (by decide +kernel)
theorem done_n2_3548_3747 : n2_3548_3747.accept 2 ⟨⟨40960000000,81920000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3548_3612 done_f2_3619_3747 (by decide +kernel)
theorem done_n2_3171_3747 : n2_3171_3747.accept 2 ⟨⟨40960000000,81920000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_3171_3542 done_n2_3548_3747 (by decide +kernel)
theorem done_n2_3755_3952 : n2_3755_3952.accept 2 ⟨⟨40960000000,81920000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3755_3867 done_f2_3873_3952 (by decide +kernel)
theorem done_n2_3171_3952 : n2_3171_3952.accept 2 ⟨⟨40960000000,81920000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_3171_3747 done_n2_3755_3952 (by decide +kernel)
theorem done_n2_167_3952 : n2_167_3952.accept 2 ⟨⟨40960000000,81920000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_167_3163 done_n2_3171_3952 (by decide +kernel)
theorem done_n2_5_3952 : n2_5_3952.accept 2 ⟨⟨0,81920000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5_157 done_n2_167_3952 (by decide +kernel)
theorem done_n2_4180_4382 : n2_4180_4382.accept 2 ⟨⟨102400000000,112640000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4180_4235 done_f2_4240_4382 (by decide +kernel)
theorem done_n2_4530_4748 : n2_4530_4748.accept 2 ⟨⟨117760000000,122880000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4530_4581 done_f2_4588_4748 (by decide +kernel)
theorem done_n2_4389_4748 : n2_4389_4748.accept 2 ⟨⟨112640000000,122880000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4389_4525 done_n2_4530_4748 (by decide +kernel)
theorem done_n2_4389_4789 : n2_4389_4789.accept 2 ⟨⟨112640000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_4389_4748 done_f2_4754_4789 (by decide +kernel)
theorem done_n2_4180_4789 : n2_4180_4789.accept 2 ⟨⟨102400000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_4180_4382 done_n2_4389_4789 (by decide +kernel)
theorem done_n2_4074_4789 : n2_4074_4789.accept 2 ⟨⟨81920000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4074_4174 done_n2_4180_4789 (by decide +kernel)
theorem done_n2_3963_4789 : n2_3963_4789.accept 2 ⟨⟨81920000000,122880000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3963_4066 done_n2_4074_4789 (by decide +kernel)
theorem done_n2_4796_4989 : n2_4796_4989.accept 2 ⟨⟨122880000000,163840000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4796_4968 done_p2_4973 (by decide +kernel)
theorem done_n2_4999_5197 : n2_4999_5197.accept 2 ⟨⟨122880000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4999_5148 done_f2_5154_5197 (by decide +kernel)
theorem done_n2_4999_5206 : n2_4999_5206.accept 2 ⟨⟨122880000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_4999_5197 done_p2_5201 (by decide +kernel)
theorem done_n2_4796_5206 : n2_4796_5206.accept 2 ⟨⟨122880000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_4796_4989 done_n2_4999_5206 (by decide +kernel)
theorem done_n2_3963_5206 : n2_3963_5206.accept 2 ⟨⟨81920000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_3963_4789 done_n2_4796_5206 (by decide +kernel)
theorem done_n2_5215_5438 : n2_5215_5438.accept 2 ⟨⟨81920000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5215_5263 done_f2_5269_5438 (by decide +kernel)
theorem done_n2_5215_5509 : n2_5215_5509.accept 2 ⟨⟨81920000000,102400000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_5215_5438 done_f2_5444_5509 (by decide +kernel)
theorem done_n2_5518_5760 : n2_5518_5760.accept 2 ⟨⟨102400000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5518_5659 done_f2_5665_5760 (by decide +kernel)
theorem done_n2_5215_5760 : n2_5215_5760.accept 2 ⟨⟨81920000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_5215_5509 done_n2_5518_5760 (by decide +kernel)
theorem done_n2_5215_5917 : n2_5215_5917.accept 2 ⟨⟨81920000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_5215_5760 done_f2_5768_5917 (by decide +kernel)
theorem done_n2_3963_5917 : n2_3963_5917.accept 2 ⟨⟨81920000000,163840000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_3963_5206 done_n2_5215_5917 (by decide +kernel)
theorem done_n2_6206_6456 : n2_6206_6456.accept 2 ⟨⟨81920000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6206_6309 done_f2_6315_6456 (by decide +kernel)
theorem done_n2_6105_6456 : n2_6105_6456.accept 2 ⟨⟨81920000000,92160000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_6105_6199 done_n2_6206_6456 (by decide +kernel)
theorem done_n2_6463_6661 : n2_6463_6661.accept 2 ⟨⟨92160000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_6463_6550 done_f2_6558_6661 (by decide +kernel)
theorem done_n2_6105_6661 : n2_6105_6661.accept 2 ⟨⟨81920000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_6105_6456 done_n2_6463_6661 (by decide +kernel)
theorem done_n2_5929_6661 : n2_5929_6661.accept 2 ⟨⟨81920000000,102400000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5929_6096 done_n2_6105_6661 (by decide +kernel)
theorem done_n2_6805_6992 : n2_6805_6992.accept 2 ⟨⟨102400000000,122880000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6805_6935 done_f2_6941_6992 (by decide +kernel)
theorem done_n2_6669_6992 : n2_6669_6992.accept 2 ⟨⟨102400000000,122880000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_6669_6797 done_n2_6805_6992 (by decide +kernel)
theorem done_n2_5929_6992 : n2_5929_6992.accept 2 ⟨⟨81920000000,122880000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_5929_6661 done_n2_6669_6992 (by decide +kernel)
theorem done_n2_7003_7317 : n2_7003_7317.accept 2 ⟨⟨81920000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7003_7184 done_f2_7191_7317 (by decide +kernel)
theorem done_n2_7003_7506 : n2_7003_7506.accept 2 ⟨⟨81920000000,102400000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_7003_7317 done_f2_7325_7506 (by decide +kernel)
theorem done_n2_7514_7752 : n2_7514_7752.accept 2 ⟨⟨102400000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7514_7625 done_f2_7632_7752 (by decide +kernel)
theorem done_n2_7759_8003 : n2_7759_8003.accept 2 ⟨⟨102400000000,122880000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7759_7868 done_f2_7875_8003 (by decide +kernel)
theorem done_n2_7514_8003 : n2_7514_8003.accept 2 ⟨⟨102400000000,122880000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_7514_7752 done_n2_7759_8003 (by decide +kernel)
theorem done_n2_7003_8003 : n2_7003_8003.accept 2 ⟨⟨81920000000,122880000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_7003_7506 done_n2_7514_8003 (by decide +kernel)
theorem done_n2_5929_8003 : n2_5929_8003.accept 2 ⟨⟨81920000000,122880000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_5929_6992 done_n2_7003_8003 (by decide +kernel)
theorem done_n2_8012_8213 : n2_8012_8213.accept 2 ⟨⟨122880000000,163840000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8012_8166 done_f2_8171_8213 (by decide +kernel)
theorem done_n2_8222_8407 : n2_8222_8407.accept 2 ⟨⟨122880000000,143360000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8222_8310 done_f2_8318_8407 (by decide +kernel)
theorem done_n2_8222_8430 : n2_8222_8430.accept 2 ⟨⟨122880000000,163840000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_8222_8407 done_p2_8412 (by decide +kernel)
theorem done_n2_8012_8430 : n2_8012_8430.accept 2 ⟨⟨122880000000,163840000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_8012_8213 done_n2_8222_8430 (by decide +kernel)
theorem done_n2_5929_8430 : n2_5929_8430.accept 2 ⟨⟨81920000000,163840000000⟩,⟨81920000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_5929_8003 done_n2_8012_8430 (by decide +kernel)
theorem done_n2_3963_8430 : n2_3963_8430.accept 2 ⟨⟨81920000000,163840000000⟩,⟨0,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_3963_5917 done_n2_5929_8430 (by decide +kernel)
theorem done_n2_8441_8659 : n2_8441_8659.accept 2 ⟨⟨81920000000,102400000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8441_8540 done_f2_8548_8659 (by decide +kernel)
theorem done_n2_8668_8859 : n2_8668_8859.accept 2 ⟨⟨102400000000,122880000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8668_8760 done_f2_8767_8859 (by decide +kernel)
theorem done_n2_8668_8952 : n2_8668_8952.accept 2 ⟨⟨102400000000,122880000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_8668_8859 done_f2_8865_8952 (by decide +kernel)
theorem done_n2_8441_8952 : n2_8441_8952.accept 2 ⟨⟨81920000000,122880000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_8441_8659 done_n2_8668_8952 (by decide +kernel)
theorem done_n2_8960_9156 : n2_8960_9156.accept 2 ⟨⟨81920000000,102400000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8960_9071 done_f2_9076_9156 (by decide +kernel)
theorem done_n2_9163_9431 : n2_9163_9431.accept 2 ⟨⟨102400000000,122880000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9163_9286 done_f2_9292_9431 (by decide +kernel)
theorem done_n2_8960_9431 : n2_8960_9431.accept 2 ⟨⟨81920000000,122880000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_8960_9156 done_n2_9163_9431 (by decide +kernel)
theorem done_n2_8441_9431 : n2_8441_9431.accept 2 ⟨⟨81920000000,122880000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_8441_8952 done_n2_8960_9431 (by decide +kernel)
theorem done_n2_9440_9726 : n2_9440_9726.accept 2 ⟨⟨122880000000,163840000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9440_9567 done_f2_9575_9726 (by decide +kernel)
theorem done_n2_8441_9726 : n2_8441_9726.accept 2 ⟨⟨81920000000,163840000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_8441_9431 done_n2_9440_9726 (by decide +kernel)
theorem done_n2_9736_9923 : n2_9736_9923.accept 2 ⟨⟨81920000000,122880000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9736_9836 done_f2_9842_9923 (by decide +kernel)
theorem done_n2_9736_10034 : n2_9736_10034.accept 2 ⟨⟨81920000000,122880000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_9736_9923 done_f2_9930_10034 (by decide +kernel)
theorem done_n2_10041_10263 : n2_10041_10263.accept 2 ⟨⟨122880000000,163840000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_10041_10184 done_f2_10194_10263 (by decide +kernel)
theorem done_n2_9736_10263 : n2_9736_10263.accept 2 ⟨⟨81920000000,163840000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_9736_10034 done_n2_10041_10263 (by decide +kernel)
theorem done_n2_8441_10263 : n2_8441_10263.accept 2 ⟨⟨81920000000,163840000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_8441_9726 done_n2_9736_10263 (by decide +kernel)
theorem done_n2_3963_10263 : n2_3963_10263.accept 2 ⟨⟨81920000000,163840000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_n2_3963_8430 done_n2_8441_10263 (by decide +kernel)
theorem done_n2_5_10263 : n2_5_10263.accept 2 ⟨⟨0,163840000000⟩,⟨0,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_n2_5_3952 done_n2_3963_10263 (by decide +kernel)
theorem agreed2 : row2.accept 2 initialBox=true := done_n2_5_10263

end OnlineRTSP.Enclose.Scroll
