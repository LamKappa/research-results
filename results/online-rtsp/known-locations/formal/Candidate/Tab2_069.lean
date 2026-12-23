import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8012 : p2_8012.accept 2 ⟨⟨122880000000,133120000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8028 : p2_8028.accept 2 ⟨⟨122880000000,128000000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8039 : p2_8039.accept 2 ⟨⟨128000000000,133120000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8028_8052 : f2_8028_8052.accept 2 ⟨⟨122880000000,133120000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8028 done_p2_8039 (by decide +kernel)
theorem done_f2_8012_8052 : f2_8012_8052.accept 2 ⟨⟨122880000000,133120000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8012 done_f2_8028_8052 (by decide +kernel)
theorem done_p2_8057 : p2_8057.accept 2 ⟨⟨133120000000,143360000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8073 : p2_8073.accept 2 ⟨⟨133120000000,143360000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8057_8091 : f2_8057_8091.accept 2 ⟨⟨133120000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8057 done_p2_8073 (by decide +kernel)
theorem done_f2_8012_8091 : f2_8012_8091.accept 2 ⟨⟨122880000000,143360000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8012_8052 done_f2_8057_8091 (by decide +kernel)
theorem done_p2_8098 : p2_8098.accept 2 ⟨⟨122880000000,133120000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8123 : p2_8123.accept 2 ⟨⟨122880000000,133120000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8098_8141 : f2_8098_8141.accept 2 ⟨⟨122880000000,133120000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8098 done_p2_8123 (by decide +kernel)
theorem done_p2_8146 : p2_8146.accept 2 ⟨⟨133120000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8098_8166 : f2_8098_8166.accept 2 ⟨⟨122880000000,143360000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8098_8141 done_p2_8146 (by decide +kernel)
theorem done_f2_8012_8166 : f2_8012_8166.accept 2 ⟨⟨122880000000,143360000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8012_8091 done_f2_8098_8166 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
