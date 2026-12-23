import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_9076 : p2_9076.accept 2 ⟨⟨81920000000,92160000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9100 : p2_9100.accept 2 ⟨⟨92160000000,97280000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9125 : p2_9125.accept 2 ⟨⟨97280000000,102400000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9100_9129 : f2_9100_9129.accept 2 ⟨⟨92160000000,102400000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9100 done_p2_9125 (by decide +kernel)
theorem done_p2_9134 : p2_9134.accept 2 ⟨⟨92160000000,102400000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9100_9156 : f2_9100_9156.accept 2 ⟨⟨92160000000,102400000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9100_9129 done_p2_9134 (by decide +kernel)
theorem done_f2_9076_9156 : f2_9076_9156.accept 2 ⟨⟨81920000000,102400000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9076 done_f2_9100_9156 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
