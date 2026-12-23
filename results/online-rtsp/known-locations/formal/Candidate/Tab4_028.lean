import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_3640 : p4_3640.accept 4 ⟨⟨51200000000,56320000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3667 : p4_3667.accept 4 ⟨⟨51200000000,53760000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3684 : p4_3684.accept 4 ⟨⟨53760000000,56320000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3667_3693 : f4_3667_3693.accept 4 ⟨⟨51200000000,56320000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3667 done_p4_3684 (by decide +kernel)
theorem done_f4_3640_3693 : f4_3640_3693.accept 4 ⟨⟨51200000000,56320000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3640 done_f4_3667_3693 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
