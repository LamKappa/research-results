import Candidate.Sheet0_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8646 : p0_8646.accept 0 ⟨⟨122880000000,143360000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8675 : p0_8675.accept 0 ⟨⟨122880000000,133120000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8696 : p0_8696.accept 0 ⟨⟨133120000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8675_8698 : f0_8675_8698.accept 0 ⟨⟨122880000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8675 done_p0_8696 (by decide +kernel)
theorem done_f0_8646_8698 : f0_8646_8698.accept 0 ⟨⟨122880000000,143360000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8646 done_f0_8675_8698 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
