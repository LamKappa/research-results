import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_19682 : p4_19682.accept 4 ⟨⟨81920000000,87040000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19709 : p4_19709.accept 4 ⟨⟨81920000000,87040000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19682_19720 : f4_19682_19720.accept 4 ⟨⟨81920000000,87040000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19682 done_p4_19709 (by decide +kernel)
theorem done_p4_19727 : p4_19727.accept 4 ⟨⟨87040000000,89600000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19752 : p4_19752.accept 4 ⟨⟨89600000000,92160000000⟩,⟨235520000000,238080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19767 : p4_19767.accept 4 ⟨⟨89600000000,92160000000⟩,⟨238080000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19752_19778 : f4_19752_19778.accept 4 ⟨⟨89600000000,92160000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19752 done_p4_19767 (by decide +kernel)
theorem done_f4_19727_19778 : f4_19727_19778.accept 4 ⟨⟨87040000000,92160000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19727 done_f4_19752_19778 (by decide +kernel)
theorem done_p4_19782 : p4_19782.accept 4 ⟨⟨87040000000,89600000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19791 : p4_19791.accept 4 ⟨⟨89600000000,92160000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19782_19809 : f4_19782_19809.accept 4 ⟨⟨87040000000,92160000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19782 done_p4_19791 (by decide +kernel)
theorem done_f4_19727_19809 : f4_19727_19809.accept 4 ⟨⟨87040000000,92160000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19727_19778 done_f4_19782_19809 (by decide +kernel)
theorem done_f4_19682_19809 : f4_19682_19809.accept 4 ⟨⟨81920000000,92160000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19682_19720 done_f4_19727_19809 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
