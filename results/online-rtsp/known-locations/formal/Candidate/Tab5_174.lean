import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_22155 : p5_22155.accept 5 ⟨⟨112640000000,117760000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22170 : p5_22170.accept 5 ⟨⟨112640000000,117760000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22155_22181 : f5_22155_22181.accept 5 ⟨⟨112640000000,117760000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22155 done_p5_22170 (by decide +kernel)
theorem done_p5_22183 : p5_22183.accept 5 ⟨⟨117760000000,122880000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22155_22186 : f5_22155_22186.accept 5 ⟨⟨112640000000,122880000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22155_22181 done_p5_22183 (by decide +kernel)
theorem done_p5_22192 : p5_22192.accept 5 ⟨⟨112640000000,117760000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_22207 : p5_22207.accept 5 ⟨⟨112640000000,117760000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22192_22218 : f5_22192_22218.accept 5 ⟨⟨112640000000,117760000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_22192 done_p5_22207 (by decide +kernel)
theorem done_p5_22222 : p5_22222.accept 5 ⟨⟨117760000000,122880000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_22192_22235 : f5_22192_22235.accept 5 ⟨⟨112640000000,122880000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_22192_22218 done_p5_22222 (by decide +kernel)
theorem done_f5_22155_22235 : f5_22155_22235.accept 5 ⟨⟨112640000000,122880000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_22155_22186 done_f5_22192_22235 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
