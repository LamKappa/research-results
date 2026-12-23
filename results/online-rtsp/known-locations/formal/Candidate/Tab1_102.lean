import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_12313 : p1_12313.accept 1 ⟨⟨92160000000,97280000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12340 : p1_12340.accept 1 ⟨⟨97280000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12313_12357 : f1_12313_12357.accept 1 ⟨⟨92160000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12313 done_p1_12340 (by decide +kernel)
theorem done_p1_12363 : p1_12363.accept 1 ⟨⟨92160000000,97280000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12378 : p1_12378.accept 1 ⟨⟨92160000000,97280000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12363_12389 : f1_12363_12389.accept 1 ⟨⟨92160000000,97280000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12363 done_p1_12378 (by decide +kernel)
theorem done_p1_12394 : p1_12394.accept 1 ⟨⟨97280000000,102400000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12407 : p1_12407.accept 1 ⟨⟨97280000000,102400000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12394_12422 : f1_12394_12422.accept 1 ⟨⟨97280000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12394 done_p1_12407 (by decide +kernel)
theorem done_f1_12363_12422 : f1_12363_12422.accept 1 ⟨⟨92160000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12363_12389 done_f1_12394_12422 (by decide +kernel)
theorem done_f1_12313_12422 : f1_12313_12422.accept 1 ⟨⟨92160000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12313_12357 done_f1_12363_12422 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
