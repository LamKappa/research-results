import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_193 : p4_193.accept 4 ⟨⟨20480000000,30720000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_213 : p4_213.accept 4 ⟨⟨30720000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_193_232 : f4_193_232.accept 4 ⟨⟨20480000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_193 done_p4_213 (by decide +kernel)
theorem done_p4_235 : p4_235.accept 4 ⟨⟨20480000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_193_257 : f4_193_257.accept 4 ⟨⟨20480000000,40960000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_193_232 done_p4_235 (by decide +kernel)
theorem done_p4_261 : p4_261.accept 4 ⟨⟨20480000000,30720000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_282 : p4_282.accept 4 ⟨⟨30720000000,40960000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_305 : p4_305.accept 4 ⟨⟨30720000000,40960000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_282_324 : f4_282_324.accept 4 ⟨⟨30720000000,40960000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_282 done_p4_305 (by decide +kernel)
theorem done_f4_261_324 : f4_261_324.accept 4 ⟨⟨20480000000,40960000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_261 done_f4_282_324 (by decide +kernel)
theorem done_f4_193_324 : f4_193_324.accept 4 ⟨⟨20480000000,40960000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_193_257 done_f4_261_324 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
