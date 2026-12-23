import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_5565 : p1_5565.accept 1 ⟨⟨20480000000,30720000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5588 : p1_5588.accept 1 ⟨⟨20480000000,30720000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5565_5610 : f1_5565_5610.accept 1 ⟨⟨20480000000,30720000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5565 done_p1_5588 (by decide +kernel)
theorem done_p1_5616 : p1_5616.accept 1 ⟨⟨30720000000,40960000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5639 : p1_5639.accept 1 ⟨⟨30720000000,40960000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5616_5657 : f1_5616_5657.accept 1 ⟨⟨30720000000,40960000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5616 done_p1_5639 (by decide +kernel)
theorem done_f1_5565_5657 : f1_5565_5657.accept 1 ⟨⟨20480000000,40960000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5565_5610 done_f1_5616_5657 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
