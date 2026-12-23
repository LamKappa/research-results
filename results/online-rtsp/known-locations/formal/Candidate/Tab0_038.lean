import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_4746 : p0_4746.accept 0 ⟨⟨61440000000,71680000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4761 : p0_4761.accept 0 ⟨⟨61440000000,71680000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4746_4784 : f0_4746_4784.accept 0 ⟨⟨61440000000,71680000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4746 done_p0_4761 (by decide +kernel)
theorem done_p0_4789 : p0_4789.accept 0 ⟨⟨71680000000,81920000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4805 : p0_4805.accept 0 ⟨⟨71680000000,76800000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4828 : p0_4828.accept 0 ⟨⟨76800000000,81920000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4805_4845 : f0_4805_4845.accept 0 ⟨⟨71680000000,81920000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4805 done_p0_4828 (by decide +kernel)
theorem done_f0_4789_4845 : f0_4789_4845.accept 0 ⟨⟨71680000000,81920000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4789 done_f0_4805_4845 (by decide +kernel)
theorem done_f0_4746_4845 : f0_4746_4845.accept 0 ⟨⟨61440000000,81920000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4746_4784 done_f0_4789_4845 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
