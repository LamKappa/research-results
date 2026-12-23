import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_6147 : p3_6147.accept 3 ⟨⟨20480000000,25600000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6166 : p3_6166.accept 3 ⟨⟨25600000000,30720000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6185 : p3_6185.accept 3 ⟨⟨25600000000,30720000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6166_6200 : f3_6166_6200.accept 3 ⟨⟨25600000000,30720000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6166 done_p3_6185 (by decide +kernel)
theorem done_f3_6147_6200 : f3_6147_6200.accept 3 ⟨⟨20480000000,30720000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6147 done_f3_6166_6200 (by decide +kernel)
theorem done_p3_6204 : p3_6204.accept 3 ⟨⟨20480000000,25600000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6229 : p3_6229.accept 3 ⟨⟨25600000000,30720000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6204_6233 : f3_6204_6233.accept 3 ⟨⟨20480000000,30720000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6204 done_p3_6229 (by decide +kernel)
theorem done_f3_6147_6233 : f3_6147_6233.accept 3 ⟨⟨20480000000,30720000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6147_6200 done_f3_6204_6233 (by decide +kernel)
theorem done_p3_6238 : p3_6238.accept 3 ⟨⟨30720000000,35840000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6254 : p3_6254.accept 3 ⟨⟨35840000000,40960000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6238_6263 : f3_6238_6263.accept 3 ⟨⟨30720000000,40960000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6238 done_p3_6254 (by decide +kernel)
theorem done_p3_6268 : p3_6268.accept 3 ⟨⟨30720000000,40960000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6238_6284 : f3_6238_6284.accept 3 ⟨⟨30720000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6238_6263 done_p3_6268 (by decide +kernel)
theorem done_f3_6147_6284 : f3_6147_6284.accept 3 ⟨⟨20480000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6147_6233 done_f3_6238_6284 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
