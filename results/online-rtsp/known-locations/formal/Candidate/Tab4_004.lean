import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_670 : p4_670.accept 4 ⟨⟨20480000000,30720000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_695 : p4_695.accept 4 ⟨⟨30720000000,35840000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_712 : p4_712.accept 4 ⟨⟨35840000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_695_726 : f4_695_726.accept 4 ⟨⟨30720000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_695 done_p4_712 (by decide +kernel)
theorem done_p4_730 : p4_730.accept 4 ⟨⟨30720000000,35840000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_749 : p4_749.accept 4 ⟨⟨35840000000,40960000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_730_765 : f4_730_765.accept 4 ⟨⟨30720000000,40960000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_730 done_p4_749 (by decide +kernel)
theorem done_f4_695_765 : f4_695_765.accept 4 ⟨⟨30720000000,40960000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_695_726 done_f4_730_765 (by decide +kernel)
theorem done_f4_670_765 : f4_670_765.accept 4 ⟨⟨20480000000,40960000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_670 done_f4_695_765 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
