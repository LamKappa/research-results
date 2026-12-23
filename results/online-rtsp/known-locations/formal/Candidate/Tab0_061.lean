import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_7369 : p0_7369.accept 0 ⟨⟨61440000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7386 : p0_7386.accept 0 ⟨⟨61440000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7369_7397 : f0_7369_7397.accept 0 ⟨⟨61440000000,71680000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7369 done_p0_7386 (by decide +kernel)
theorem done_p0_7403 : p0_7403.accept 0 ⟨⟨71680000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7425 : p0_7425.accept 0 ⟨⟨71680000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7403_7436 : f0_7403_7436.accept 0 ⟨⟨71680000000,81920000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7403 done_p0_7425 (by decide +kernel)
theorem done_f0_7369_7436 : f0_7369_7436.accept 0 ⟨⟨61440000000,81920000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7369_7397 done_f0_7403_7436 (by decide +kernel)
theorem done_p0_7441 : p0_7441.accept 0 ⟨⟨61440000000,71680000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7463 : p0_7463.accept 0 ⟨⟨71680000000,81920000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7441_7485 : f0_7441_7485.accept 0 ⟨⟨61440000000,81920000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_7441 done_p0_7463 (by decide +kernel)
theorem done_f0_7369_7485 : f0_7369_7485.accept 0 ⟨⟨61440000000,81920000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7369_7436 done_f0_7441_7485 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
