import Candidate.Sheet0_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8476 : p0_8476.accept 0 ⟨⟨102400000000,107520000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8489 : p0_8489.accept 0 ⟨⟨107520000000,112640000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8476_8501 : f0_8476_8501.accept 0 ⟨⟨102400000000,112640000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8476 done_p0_8489 (by decide +kernel)
theorem done_p0_8507 : p0_8507.accept 0 ⟨⟨112640000000,117760000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8526 : p0_8526.accept 0 ⟨⟨117760000000,122880000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8507_8538 : f0_8507_8538.accept 0 ⟨⟨112640000000,122880000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8507 done_p0_8526 (by decide +kernel)
theorem done_f0_8476_8538 : f0_8476_8538.accept 0 ⟨⟨102400000000,122880000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8476_8501 done_f0_8507_8538 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
