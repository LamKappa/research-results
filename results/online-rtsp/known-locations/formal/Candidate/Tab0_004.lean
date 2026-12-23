import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_497 : p0_497.accept 0 ⟨⟨10240000000,20480000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_513 : p0_513.accept 0 ⟨⟨10240000000,15360000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_538 : p0_538.accept 0 ⟨⟨15360000000,20480000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_513_555 : f0_513_555.accept 0 ⟨⟨10240000000,20480000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_513 done_p0_538 (by decide +kernel)
theorem done_f0_497_555 : f0_497_555.accept 0 ⟨⟨10240000000,20480000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_497 done_f0_513_555 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
