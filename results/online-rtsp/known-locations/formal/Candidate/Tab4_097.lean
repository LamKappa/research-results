import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_12495 : p4_12495.accept 4 ⟨⟨81920000000,87040000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12503 : p4_12503.accept 4 ⟨⟨87040000000,92160000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12495_12522 : f4_12495_12522.accept 4 ⟨⟨81920000000,92160000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12495 done_p4_12503 (by decide +kernel)
theorem done_p4_12526 : p4_12526.accept 4 ⟨⟨81920000000,87040000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12545 : p4_12545.accept 4 ⟨⟨87040000000,92160000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12526_12557 : f4_12526_12557.accept 4 ⟨⟨81920000000,92160000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12526 done_p4_12545 (by decide +kernel)
theorem done_f4_12495_12557 : f4_12495_12557.accept 4 ⟨⟨81920000000,92160000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12495_12522 done_f4_12526_12557 (by decide +kernel)
theorem done_p4_12562 : p4_12562.accept 4 ⟨⟨92160000000,102400000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12578 : p4_12578.accept 4 ⟨⟨92160000000,102400000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12562_12592 : f4_12562_12592.accept 4 ⟨⟨92160000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12562 done_p4_12578 (by decide +kernel)
theorem done_f4_12495_12592 : f4_12495_12592.accept 4 ⟨⟨81920000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12495_12557 done_f4_12562_12592 (by decide +kernel)
theorem done_p4_12598 : p4_12598.accept 4 ⟨⟨81920000000,92160000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12619 : p4_12619.accept 4 ⟨⟨81920000000,92160000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12598_12636 : f4_12598_12636.accept 4 ⟨⟨81920000000,92160000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12598 done_p4_12619 (by decide +kernel)
theorem done_p4_12641 : p4_12641.accept 4 ⟨⟨92160000000,102400000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12658 : p4_12658.accept 4 ⟨⟨92160000000,102400000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12641_12679 : f4_12641_12679.accept 4 ⟨⟨92160000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12641 done_p4_12658 (by decide +kernel)
theorem done_f4_12598_12679 : f4_12598_12679.accept 4 ⟨⟨81920000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12598_12636 done_f4_12641_12679 (by decide +kernel)
theorem done_f4_12495_12679 : f4_12495_12679.accept 4 ⟨⟨81920000000,102400000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12495_12592 done_f4_12598_12679 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
