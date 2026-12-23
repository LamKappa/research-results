import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_6105 : p2_6105.accept 2 ⟨⟨81920000000,87040000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6130 : p2_6130.accept 2 ⟨⟨81920000000,84480000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6145 : p2_6145.accept 2 ⟨⟨84480000000,87040000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6130_6156 : f2_6130_6156.accept 2 ⟨⟨81920000000,87040000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6130 done_p2_6145 (by decide +kernel)
theorem done_f2_6105_6156 : f2_6105_6156.accept 2 ⟨⟨81920000000,87040000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6105 done_f2_6130_6156 (by decide +kernel)
theorem done_p2_6161 : p2_6161.accept 2 ⟨⟨87040000000,92160000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6177 : p2_6177.accept 2 ⟨⟨87040000000,92160000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6161_6199 : f2_6161_6199.accept 2 ⟨⟨87040000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6161 done_p2_6177 (by decide +kernel)
theorem done_f2_6105_6199 : f2_6105_6199.accept 2 ⟨⟨81920000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6105_6156 done_f2_6161_6199 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
