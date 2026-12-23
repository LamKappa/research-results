import Candidate.Sheet2_00
import Candidate.Sheet2_01
import Candidate.Sheet2_02
import Candidate.Sheet2_03
import Candidate.Sheet2_04
import Candidate.Sheet2_05
import Candidate.Sheet2_06
namespace OnlineRTSP.Enclose.Scroll

def n2_288_522 : Schedule := xx f2_288_335 f2_342_522
def n2_167_522 : Schedule := px f2_167_281 n2_288_522
def n2_588_881 : Schedule := px f2_588_716 f2_724_881
def n2_527_881 : Schedule := px f2_527_580 n2_588_881
def n2_167_881 : Schedule := xx n2_167_522 n2_527_881
def n2_1195_1405 : Schedule := px f2_1195_1342 f2_1348_1405
def n2_1134_1405 : Schedule := xx f2_1134_1188 n2_1195_1405
def n2_1134_1470 : Schedule := px n2_1134_1405 f2_1410_1470
def n2_1076_1470 : Schedule := xx f2_1076_1127 n2_1134_1470
def n2_887_1470 : Schedule := px f2_887_1069 n2_1076_1470
def n2_167_1470 : Schedule := xx n2_167_881 n2_887_1470
def n2_1648_1912 : Schedule := xx f2_1648_1807 f2_1813_1912
def n2_1919_2107 : Schedule := xx f2_1919_2000 f2_2007_2107
def n2_1648_2107 : Schedule := px n2_1648_1912 n2_1919_2107
def n2_2243_2472 : Schedule := xx f2_2243_2359 f2_2366_2472
def n2_2115_2472 : Schedule := px f2_2115_2235 n2_2243_2472
def n2_1648_2472 : Schedule := xx n2_1648_2107 n2_2115_2472
def n2_1477_2472 : Schedule := px f2_1477_1637 n2_1648_2472
def n2_2734_2944 : Schedule := xx f2_2734_2851 f2_2857_2944
def n2_2599_2944 : Schedule := px f2_2599_2727 n2_2734_2944
def n2_2952_3163 : Schedule := px f2_2952_3060 f2_3067_3163
def n2_2599_3163 : Schedule := xx n2_2599_2944 n2_2952_3163
def n2_2478_3163 : Schedule := px f2_2478_2590 n2_2599_3163
def n2_1477_3163 : Schedule := xx n2_1477_2472 n2_2478_3163
def n2_167_3163 : Schedule := xx n2_167_1470 n2_1477_3163
def n2_3279_3542 : Schedule := xx f2_3279_3441 f2_3448_3542
def n2_3171_3542 : Schedule := px f2_3171_3271 n2_3279_3542
def n2_3548_3747 : Schedule := px f2_3548_3612 f2_3619_3747
def n2_3171_3747 : Schedule := xx n2_3171_3542 n2_3548_3747
def n2_3755_3952 : Schedule := xx f2_3755_3867 f2_3873_3952
def n2_3171_3952 : Schedule := xx n2_3171_3747 n2_3755_3952
def n2_167_3952 : Schedule := xx n2_167_3163 n2_3171_3952
def n2_5_3952 : Schedule := px f2_5_157 n2_167_3952
def n2_4180_4382 : Schedule := xx f2_4180_4235 f2_4240_4382
def n2_4530_4748 : Schedule := xx f2_4530_4581 f2_4588_4748
def n2_4389_4748 : Schedule := px f2_4389_4525 n2_4530_4748
def n2_4389_4789 : Schedule := xx n2_4389_4748 f2_4754_4789
def n2_4180_4789 : Schedule := px n2_4180_4382 n2_4389_4789
def n2_4074_4789 : Schedule := px f2_4074_4174 n2_4180_4789
def n2_3963_4789 : Schedule := xx f2_3963_4066 n2_4074_4789
def n2_4796_4989 : Schedule := px f2_4796_4968 p2_4973
def n2_4999_5197 : Schedule := px f2_4999_5148 f2_5154_5197
def n2_4999_5206 : Schedule := px n2_4999_5197 p2_5201
def n2_4796_5206 : Schedule := xx n2_4796_4989 n2_4999_5206
def n2_3963_5206 : Schedule := px n2_3963_4789 n2_4796_5206
def n2_5215_5438 : Schedule := px f2_5215_5263 f2_5269_5438
def n2_5215_5509 : Schedule := xx n2_5215_5438 f2_5444_5509
def n2_5518_5760 : Schedule := xx f2_5518_5659 f2_5665_5760
def n2_5215_5760 : Schedule := px n2_5215_5509 n2_5518_5760
def n2_5215_5917 : Schedule := px n2_5215_5760 f2_5768_5917
def n2_3963_5917 : Schedule := xx n2_3963_5206 n2_5215_5917
def n2_6206_6456 : Schedule := px f2_6206_6309 f2_6315_6456
def n2_6105_6456 : Schedule := xx f2_6105_6199 n2_6206_6456
def n2_6463_6661 : Schedule := xx f2_6463_6550 f2_6558_6661
def n2_6105_6661 : Schedule := px n2_6105_6456 n2_6463_6661
def n2_5929_6661 : Schedule := xx f2_5929_6096 n2_6105_6661
def n2_6805_6992 : Schedule := px f2_6805_6935 f2_6941_6992
def n2_6669_6992 : Schedule := xx f2_6669_6797 n2_6805_6992
def n2_5929_6992 : Schedule := px n2_5929_6661 n2_6669_6992
def n2_7003_7317 : Schedule := px f2_7003_7184 f2_7191_7317
def n2_7003_7506 : Schedule := xx n2_7003_7317 f2_7325_7506
def n2_7514_7752 : Schedule := px f2_7514_7625 f2_7632_7752
def n2_7759_8003 : Schedule := px f2_7759_7868 f2_7875_8003
def n2_7514_8003 : Schedule := xx n2_7514_7752 n2_7759_8003
def n2_7003_8003 : Schedule := px n2_7003_7506 n2_7514_8003
def n2_5929_8003 : Schedule := xx n2_5929_6992 n2_7003_8003
def n2_8012_8213 : Schedule := px f2_8012_8166 f2_8171_8213
def n2_8222_8407 : Schedule := xx f2_8222_8310 f2_8318_8407
def n2_8222_8430 : Schedule := px n2_8222_8407 p2_8412
def n2_8012_8430 : Schedule := xx n2_8012_8213 n2_8222_8430
def n2_5929_8430 : Schedule := px n2_5929_8003 n2_8012_8430
def n2_3963_8430 : Schedule := xx n2_3963_5917 n2_5929_8430
def n2_8441_8659 : Schedule := xx f2_8441_8540 f2_8548_8659
def n2_8668_8859 : Schedule := px f2_8668_8760 f2_8767_8859
def n2_8668_8952 : Schedule := xx n2_8668_8859 f2_8865_8952
def n2_8441_8952 : Schedule := px n2_8441_8659 n2_8668_8952
def n2_8960_9156 : Schedule := xx f2_8960_9071 f2_9076_9156
def n2_9163_9431 : Schedule := xx f2_9163_9286 f2_9292_9431
def n2_8960_9431 : Schedule := px n2_8960_9156 n2_9163_9431
def n2_8441_9431 : Schedule := xx n2_8441_8952 n2_8960_9431
def n2_9440_9726 : Schedule := xx f2_9440_9567 f2_9575_9726
def n2_8441_9726 : Schedule := px n2_8441_9431 n2_9440_9726
def n2_9736_9923 : Schedule := px f2_9736_9836 f2_9842_9923
def n2_9736_10034 : Schedule := xx n2_9736_9923 f2_9930_10034
def n2_10041_10263 : Schedule := xx f2_10041_10184 f2_10194_10263
def n2_9736_10263 : Schedule := px n2_9736_10034 n2_10041_10263
def n2_8441_10263 : Schedule := xx n2_8441_9726 n2_9736_10263
def n2_3963_10263 : Schedule := xx n2_3963_8430 n2_8441_10263
def n2_5_10263 : Schedule := px n2_5_3952 n2_3963_10263

def row2 : Schedule := n2_5_10263

end OnlineRTSP.Enclose.Scroll
