import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_6969 : p0_6969.accept 0 ⟨⟨61440000000,66560000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6989 : p0_6989.accept 0 ⟨⟨66560000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6969_7007 : f0_6969_7007.accept 0 ⟨⟨61440000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6969 done_p0_6989 (by decide +kernel)
theorem done_p0_7012 : p0_7012.accept 0 ⟨⟨61440000000,66560000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7034 : p0_7034.accept 0 ⟨⟨66560000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7012_7052 : f0_7012_7052.accept 0 ⟨⟨61440000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_7012 done_p0_7034 (by decide +kernel)
theorem done_f0_6969_7052 : f0_6969_7052.accept 0 ⟨⟨61440000000,71680000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6969_7007 done_f0_7012_7052 (by decide +kernel)
theorem done_p0_7059 : p0_7059.accept 0 ⟨⟨71680000000,76800000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7077 : p0_7077.accept 0 ⟨⟨76800000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7059_7088 : f0_7059_7088.accept 0 ⟨⟨71680000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_7059 done_p0_7077 (by decide +kernel)
theorem done_p0_7093 : p0_7093.accept 0 ⟨⟨71680000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7059_7107 : f0_7059_7107.accept 0 ⟨⟨71680000000,81920000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7059_7088 done_p0_7093 (by decide +kernel)
theorem done_f0_6969_7107 : f0_6969_7107.accept 0 ⟨⟨61440000000,81920000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6969_7052 done_f0_7059_7107 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
