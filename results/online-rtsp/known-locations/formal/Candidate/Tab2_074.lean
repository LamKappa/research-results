import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8441 : p2_8441.accept 2 ⟨⟨81920000000,92160000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8456 : p2_8456.accept 2 ⟨⟨81920000000,92160000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8441_8471 : f2_8441_8471.accept 2 ⟨⟨81920000000,92160000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8441 done_p2_8456 (by decide +kernel)
theorem done_p2_8477 : p2_8477.accept 2 ⟨⟨92160000000,97280000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8493 : p2_8493.accept 2 ⟨⟨97280000000,102400000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8508 : p2_8508.accept 2 ⟨⟨97280000000,102400000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8493_8517 : f2_8493_8517.accept 2 ⟨⟨97280000000,102400000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8493 done_p2_8508 (by decide +kernel)
theorem done_f2_8477_8517 : f2_8477_8517.accept 2 ⟨⟨92160000000,102400000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8477 done_f2_8493_8517 (by decide +kernel)
theorem done_p2_8521 : p2_8521.accept 2 ⟨⟨92160000000,102400000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8477_8540 : f2_8477_8540.accept 2 ⟨⟨92160000000,102400000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8477_8517 done_p2_8521 (by decide +kernel)
theorem done_f2_8441_8540 : f2_8441_8540.accept 2 ⟨⟨81920000000,102400000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8441_8471 done_f2_8477_8540 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
