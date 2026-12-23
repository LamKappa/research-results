import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_6890 : p0_6890.accept 0 ⟨⟨40960000000,51200000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6910 : p0_6910.accept 0 ⟨⟨40960000000,51200000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6890_6924 : f0_6890_6924.accept 0 ⟨⟨40960000000,51200000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6890 done_p0_6910 (by decide +kernel)
theorem done_p0_6930 : p0_6930.accept 0 ⟨⟨51200000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6950 : p0_6950.accept 0 ⟨⟨51200000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6930_6961 : f0_6930_6961.accept 0 ⟨⟨51200000000,61440000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6930 done_p0_6950 (by decide +kernel)
theorem done_f0_6890_6961 : f0_6890_6961.accept 0 ⟨⟨40960000000,61440000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6890_6924 done_f0_6930_6961 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
