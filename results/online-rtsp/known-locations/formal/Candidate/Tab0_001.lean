import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_17 : p0_17.accept 0 ⟨⟨5120000000,10240000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_28 : p0_28.accept 0 ⟨⟨5120000000,10240000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_17_44 : f0_17_44.accept 0 ⟨⟨5120000000,10240000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_17 done_p0_28 (by decide +kernel)
theorem done_p0_47 : p0_47.accept 0 ⟨⟨5120000000,10240000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_17_63 : f0_17_63.accept 0 ⟨⟨5120000000,10240000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_17_44 done_p0_47 (by decide +kernel)
theorem done_p0_67 : p0_67.accept 0 ⟨⟨5120000000,10240000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_86 : p0_86.accept 0 ⟨⟨5120000000,10240000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_67_102 : f0_67_102.accept 0 ⟨⟨5120000000,10240000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_67 done_p0_86 (by decide +kernel)
theorem done_f0_17_102 : f0_17_102.accept 0 ⟨⟨5120000000,10240000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_17_63 done_f0_67_102 (by decide +kernel)
theorem done_p0_107 : p0_107.accept 0 ⟨⟨5120000000,10240000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_126 : p0_126.accept 0 ⟨⟨5120000000,10240000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_107_142 : f0_107_142.accept 0 ⟨⟨5120000000,10240000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_107 done_p0_126 (by decide +kernel)
theorem done_p0_146 : p0_146.accept 0 ⟨⟨5120000000,10240000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_165 : p0_165.accept 0 ⟨⟨5120000000,10240000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_146_181 : f0_146_181.accept 0 ⟨⟨5120000000,10240000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_146 done_p0_165 (by decide +kernel)
theorem done_f0_107_181 : f0_107_181.accept 0 ⟨⟨5120000000,10240000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_107_142 done_f0_146_181 (by decide +kernel)
theorem done_f0_17_181 : f0_17_181.accept 0 ⟨⟨5120000000,10240000000⟩,⟨0,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_17_102 done_f0_107_181 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
