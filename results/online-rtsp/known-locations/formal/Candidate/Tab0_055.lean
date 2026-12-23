import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_6664 : p0_6664.accept 0 ⟨⟨71680000000,76800000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6690 : p0_6690.accept 0 ⟨⟨76800000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6664_6701 : f0_6664_6701.accept 0 ⟨⟨71680000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6664 done_p0_6690 (by decide +kernel)
theorem done_p0_6707 : p0_6707.accept 0 ⟨⟨71680000000,76800000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6725 : p0_6725.accept 0 ⟨⟨76800000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6707_6736 : f0_6707_6736.accept 0 ⟨⟨71680000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6707 done_p0_6725 (by decide +kernel)
theorem done_f0_6664_6736 : f0_6664_6736.accept 0 ⟨⟨71680000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6664_6701 done_f0_6707_6736 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
