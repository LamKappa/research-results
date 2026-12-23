import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_5062 : p1_5062.accept 1 ⟨⟨20480000000,25600000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5077 : p1_5077.accept 1 ⟨⟨20480000000,25600000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5062_5088 : f1_5062_5088.accept 1 ⟨⟨20480000000,25600000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5062 done_p1_5077 (by decide +kernel)
theorem done_p1_5093 : p1_5093.accept 1 ⟨⟨25600000000,30720000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5062_5113 : f1_5062_5113.accept 1 ⟨⟨20480000000,30720000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5062_5088 done_p1_5093 (by decide +kernel)
theorem done_p1_5119 : p1_5119.accept 1 ⟨⟨20480000000,25600000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5134 : p1_5134.accept 1 ⟨⟨20480000000,25600000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5119_5145 : f1_5119_5145.accept 1 ⟨⟨20480000000,25600000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5119 done_p1_5134 (by decide +kernel)
theorem done_p1_5150 : p1_5150.accept 1 ⟨⟨25600000000,30720000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5119_5172 : f1_5119_5172.accept 1 ⟨⟨20480000000,30720000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5119_5145 done_p1_5150 (by decide +kernel)
theorem done_f1_5062_5172 : f1_5062_5172.accept 1 ⟨⟨20480000000,30720000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5062_5113 done_f1_5119_5172 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
