import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_4852 : p0_4852.accept 0 ⟨⟨61440000000,66560000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4875 : p0_4875.accept 0 ⟨⟨66560000000,71680000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4852_4897 : f0_4852_4897.accept 0 ⟨⟨61440000000,71680000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4852 done_p0_4875 (by decide +kernel)
theorem done_p0_4904 : p0_4904.accept 0 ⟨⟨71680000000,76800000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4924 : p0_4924.accept 0 ⟨⟨76800000000,81920000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4904_4938 : f0_4904_4938.accept 0 ⟨⟨71680000000,81920000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4904 done_p0_4924 (by decide +kernel)
theorem done_f0_4852_4938 : f0_4852_4938.accept 0 ⟨⟨61440000000,81920000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4852_4897 done_f0_4904_4938 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
