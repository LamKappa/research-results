import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_2626 : p4_2626.accept 4 ⟨⟨40960000000,43520000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2644 : p4_2644.accept 4 ⟨⟨43520000000,46080000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2658 : p4_2658.accept 4 ⟨⟨43520000000,46080000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2644_2669 : f4_2644_2669.accept 4 ⟨⟨43520000000,46080000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2644 done_p4_2658 (by decide +kernel)
theorem done_f4_2626_2669 : f4_2626_2669.accept 4 ⟨⟨40960000000,46080000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2626 done_f4_2644_2669 (by decide +kernel)
theorem done_p4_2673 : p4_2673.accept 4 ⟨⟨40960000000,43520000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2688 : p4_2688.accept 4 ⟨⟨43520000000,46080000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2703 : p4_2703.accept 4 ⟨⟨43520000000,46080000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2688_2718 : f4_2688_2718.accept 4 ⟨⟨43520000000,46080000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2688 done_p4_2703 (by decide +kernel)
theorem done_f4_2673_2718 : f4_2673_2718.accept 4 ⟨⟨40960000000,46080000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2673 done_f4_2688_2718 (by decide +kernel)
theorem done_f4_2626_2718 : f4_2626_2718.accept 4 ⟨⟨40960000000,46080000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2626_2669 done_f4_2673_2718 (by decide +kernel)
theorem done_p4_2723 : p4_2723.accept 4 ⟨⟨46080000000,48640000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2732 : p4_2732.accept 4 ⟨⟨48640000000,49920000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2739 : p4_2739.accept 4 ⟨⟨49920000000,51200000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2732_2761 : f4_2732_2761.accept 4 ⟨⟨48640000000,51200000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2732 done_p4_2739 (by decide +kernel)
theorem done_p4_2763 : p4_2763.accept 4 ⟨⟨48640000000,51200000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2732_2764 : f4_2732_2764.accept 4 ⟨⟨48640000000,51200000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2732_2761 done_p4_2763 (by decide +kernel)
theorem done_f4_2723_2764 : f4_2723_2764.accept 4 ⟨⟨46080000000,51200000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2723 done_f4_2732_2764 (by decide +kernel)
theorem done_p4_2768 : p4_2768.accept 4 ⟨⟨46080000000,51200000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2723_2783 : f4_2723_2783.accept 4 ⟨⟨46080000000,51200000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2723_2764 done_p4_2768 (by decide +kernel)
theorem done_f4_2626_2783 : f4_2626_2783.accept 4 ⟨⟨40960000000,51200000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_2626_2718 done_f4_2723_2783 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
