import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_6244 : p1_6244.accept 1 ⟨⟨61440000000,71680000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6264 : p1_6264.accept 1 ⟨⟨61440000000,71680000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6244_6282 : f1_6244_6282.accept 1 ⟨⟨61440000000,71680000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6244 done_p1_6264 (by decide +kernel)
theorem done_p1_6287 : p1_6287.accept 1 ⟨⟨71680000000,81920000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6302 : p1_6302.accept 1 ⟨⟨71680000000,76800000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6316 : p1_6316.accept 1 ⟨⟨76800000000,81920000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6302_6327 : f1_6302_6327.accept 1 ⟨⟨71680000000,81920000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6302 done_p1_6316 (by decide +kernel)
theorem done_f1_6287_6327 : f1_6287_6327.accept 1 ⟨⟨71680000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6287 done_f1_6302_6327 (by decide +kernel)
theorem done_f1_6244_6327 : f1_6244_6327.accept 1 ⟨⟨61440000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6244_6282 done_f1_6287_6327 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
