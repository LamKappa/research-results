import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_23641 : p4_23641.accept 4 ⟨⟨92160000000,97280000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23656 : p4_23656.accept 4 ⟨⟨92160000000,97280000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23641_23667 : f4_23641_23667.accept 4 ⟨⟨92160000000,97280000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23641 done_p4_23656 (by decide +kernel)
theorem done_p4_23675 : p4_23675.accept 4 ⟨⟨97280000000,99840000000⟩,⟨276480000000,279040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23695 : p4_23695.accept 4 ⟨⟨97280000000,99840000000⟩,⟨279040000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23675_23712 : f4_23675_23712.accept 4 ⟨⟨97280000000,99840000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23675 done_p4_23695 (by decide +kernel)
theorem done_p4_23715 : p4_23715.accept 4 ⟨⟨99840000000,102400000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23675_23719 : f4_23675_23719.accept 4 ⟨⟨97280000000,102400000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_23675_23712 done_p4_23715 (by decide +kernel)
theorem done_p4_23723 : p4_23723.accept 4 ⟨⟨97280000000,99840000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23747 : p4_23747.accept 4 ⟨⟨99840000000,102400000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23723_23756 : f4_23723_23756.accept 4 ⟨⟨97280000000,102400000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23723 done_p4_23747 (by decide +kernel)
theorem done_f4_23675_23756 : f4_23675_23756.accept 4 ⟨⟨97280000000,102400000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23675_23719 done_f4_23723_23756 (by decide +kernel)
theorem done_f4_23641_23756 : f4_23641_23756.accept 4 ⟨⟨92160000000,102400000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_23641_23667 done_f4_23675_23756 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
