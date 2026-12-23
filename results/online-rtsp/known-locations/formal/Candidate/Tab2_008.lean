import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_1076 : p2_1076.accept 2 ⟨⟨61440000000,71680000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1091 : p2_1091.accept 2 ⟨⟨61440000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1076_1104 : f2_1076_1104.accept 2 ⟨⟨61440000000,71680000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1076 done_p2_1091 (by decide +kernel)
theorem done_p2_1109 : p2_1109.accept 2 ⟨⟨71680000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1076_1127 : f2_1076_1127.accept 2 ⟨⟨61440000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1076_1104 done_p2_1109 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
