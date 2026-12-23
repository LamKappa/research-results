import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8195 : p0_8195.accept 0 ⟨⟨81920000000,87040000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8210 : p0_8210.accept 0 ⟨⟨87040000000,92160000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8195_8224 : f0_8195_8224.accept 0 ⟨⟨81920000000,92160000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8195 done_p0_8210 (by decide +kernel)
theorem done_p0_8230 : p0_8230.accept 0 ⟨⟨92160000000,97280000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8249 : p0_8249.accept 0 ⟨⟨97280000000,102400000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8230_8261 : f0_8230_8261.accept 0 ⟨⟨92160000000,102400000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8230 done_p0_8249 (by decide +kernel)
theorem done_f0_8195_8261 : f0_8195_8261.accept 0 ⟨⟨81920000000,102400000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8195_8224 done_f0_8230_8261 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
