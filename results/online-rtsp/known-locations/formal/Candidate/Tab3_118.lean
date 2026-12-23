import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_15262 : p3_15262.accept 3 ⟨⟨133120000000,138240000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15283 : p3_15283.accept 3 ⟨⟨133120000000,138240000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15262_15287 : f3_15262_15287.accept 3 ⟨⟨133120000000,138240000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15262 done_p3_15283 (by decide +kernel)
theorem done_p3_15291 : p3_15291.accept 3 ⟨⟨138240000000,143360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15262_15300 : f3_15262_15300.accept 3 ⟨⟨133120000000,143360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15262_15287 done_p3_15291 (by decide +kernel)
theorem done_p3_15305 : p3_15305.accept 3 ⟨⟨133120000000,138240000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15320 : p3_15320.accept 3 ⟨⟨138240000000,143360000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15305_15329 : f3_15305_15329.accept 3 ⟨⟨133120000000,143360000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15305 done_p3_15320 (by decide +kernel)
theorem done_f3_15262_15329 : f3_15262_15329.accept 3 ⟨⟨133120000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15262_15300 done_f3_15305_15329 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
