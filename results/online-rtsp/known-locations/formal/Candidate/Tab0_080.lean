import Candidate.Sheet0_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8730 : p0_8730.accept 0 ⟨⟨163520000000,163600000000⟩,⟨320000000,400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8733 : p0_8733.accept 0 ⟨⟨163600000000,163680000000⟩,⟨320000000,360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8754 : p0_8754.accept 0 ⟨⟨163600000000,163640000000⟩,⟨360000000,400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8759 : p0_8759.accept 0 ⟨⟨163640000000,163680000000⟩,⟨360000000,380000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8778 : p0_8778.accept 0 ⟨⟨163640000000,163680000000⟩,⟨380000000,400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8759_8787 : f0_8759_8787.accept 0 ⟨⟨163640000000,163680000000⟩,⟨360000000,400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8759 done_p0_8778 (by decide +kernel)
theorem done_f0_8754_8787 : f0_8754_8787.accept 0 ⟨⟨163600000000,163680000000⟩,⟨360000000,400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8754 done_f0_8759_8787 (by decide +kernel)
theorem done_f0_8733_8787 : f0_8733_8787.accept 0 ⟨⟨163600000000,163680000000⟩,⟨320000000,400000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8733 done_f0_8754_8787 (by decide +kernel)
theorem done_f0_8730_8787 : f0_8730_8787.accept 0 ⟨⟨163520000000,163680000000⟩,⟨320000000,400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8730 done_f0_8733_8787 (by decide +kernel)
theorem done_p0_8789 : p0_8789.accept 0 ⟨⟨163520000000,163600000000⟩,⟨400000000,480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8794 : p0_8794.accept 0 ⟨⟨163600000000,163680000000⟩,⟨400000000,440000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8820 : p0_8820.accept 0 ⟨⟨163600000000,163680000000⟩,⟨440000000,480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8794_8840 : f0_8794_8840.accept 0 ⟨⟨163600000000,163680000000⟩,⟨400000000,480000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8794 done_p0_8820 (by decide +kernel)
theorem done_f0_8789_8840 : f0_8789_8840.accept 0 ⟨⟨163520000000,163680000000⟩,⟨400000000,480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8789 done_f0_8794_8840 (by decide +kernel)
theorem done_f0_8730_8840 : f0_8730_8840.accept 0 ⟨⟨163520000000,163680000000⟩,⟨320000000,480000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8730_8787 done_f0_8789_8840 (by decide +kernel)
theorem done_p0_8841 : p0_8841.accept 0 ⟨⟨163680000000,163840000000⟩,⟨320000000,480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8730_8841 : f0_8730_8841.accept 0 ⟨⟨163520000000,163840000000⟩,⟨320000000,480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8730_8840 done_p0_8841 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
