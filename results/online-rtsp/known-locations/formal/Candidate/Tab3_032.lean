import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_4105 : p3_4105.accept 3 ⟨⟨30720000000,35840000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4120 : p3_4120.accept 3 ⟨⟨30720000000,35840000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4105_4131 : f3_4105_4131.accept 3 ⟨⟨30720000000,35840000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4105 done_p3_4120 (by decide +kernel)
theorem done_p3_4136 : p3_4136.accept 3 ⟨⟨35840000000,40960000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4153 : p3_4153.accept 3 ⟨⟨35840000000,40960000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4136_4164 : f3_4136_4164.accept 3 ⟨⟨35840000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4136 done_p3_4153 (by decide +kernel)
theorem done_f3_4105_4164 : f3_4105_4164.accept 3 ⟨⟨30720000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4105_4131 done_f3_4136_4164 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
