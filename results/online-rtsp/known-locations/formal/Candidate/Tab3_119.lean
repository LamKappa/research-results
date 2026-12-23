import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_15337 : p3_15337.accept 3 ⟨⟨143360000000,153600000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15360 : p3_15360.accept 3 ⟨⟨143360000000,153600000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15337_15365 : f3_15337_15365.accept 3 ⟨⟨143360000000,153600000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15337 done_p3_15360 (by decide +kernel)
theorem done_p3_15366 : p3_15366.accept 3 ⟨⟨153600000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15337_15366 : f3_15337_15366.accept 3 ⟨⟨143360000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15337_15365 done_p3_15366 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
