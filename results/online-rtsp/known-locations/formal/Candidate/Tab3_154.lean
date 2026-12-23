import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_19601 : p3_19601.accept 3 ⟨⟨81920000000,87040000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19612 : p3_19612.accept 3 ⟨⟨87040000000,92160000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19601_19632 : f3_19601_19632.accept 3 ⟨⟨81920000000,92160000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19601 done_p3_19612 (by decide +kernel)
theorem done_p3_19636 : p3_19636.accept 3 ⟨⟨81920000000,92160000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19601_19647 : f3_19601_19647.accept 3 ⟨⟨81920000000,92160000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19601_19632 done_p3_19636 (by decide +kernel)
theorem done_p3_19653 : p3_19653.accept 3 ⟨⟨92160000000,102400000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19679 : p3_19679.accept 3 ⟨⟨92160000000,97280000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19694 : p3_19694.accept 3 ⟨⟨92160000000,97280000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19679_19705 : f3_19679_19705.accept 3 ⟨⟨92160000000,97280000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19679 done_p3_19694 (by decide +kernel)
theorem done_p3_19708 : p3_19708.accept 3 ⟨⟨97280000000,102400000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19679_19712 : f3_19679_19712.accept 3 ⟨⟨92160000000,102400000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19679_19705 done_p3_19708 (by decide +kernel)
theorem done_f3_19653_19712 : f3_19653_19712.accept 3 ⟨⟨92160000000,102400000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19653 done_f3_19679_19712 (by decide +kernel)
theorem done_f3_19601_19712 : f3_19601_19712.accept 3 ⟨⟨81920000000,102400000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19601_19647 done_f3_19653_19712 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
