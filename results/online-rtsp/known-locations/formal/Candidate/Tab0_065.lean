import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_7910 : p0_7910.accept 0 ⟨⟨81920000000,92160000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7929 : p0_7929.accept 0 ⟨⟨81920000000,87040000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7953 : p0_7953.accept 0 ⟨⟨87040000000,89600000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7960 : p0_7960.accept 0 ⟨⟨89600000000,92160000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7953_7982 : f0_7953_7982.accept 0 ⟨⟨87040000000,92160000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_7953 done_p0_7960 (by decide +kernel)
theorem done_p0_7986 : p0_7986.accept 0 ⟨⟨87040000000,92160000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7953_8003 : f0_7953_8003.accept 0 ⟨⟨87040000000,92160000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7953_7982 done_p0_7986 (by decide +kernel)
theorem done_f0_7929_8003 : f0_7929_8003.accept 0 ⟨⟨81920000000,92160000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_7929 done_f0_7953_8003 (by decide +kernel)
theorem done_f0_7910_8003 : f0_7910_8003.accept 0 ⟨⟨81920000000,92160000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7910 done_f0_7929_8003 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
