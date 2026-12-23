import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_16732 : p4_16732.accept 4 ⟨⟨97280000000,99840000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16758 : p4_16758.accept 4 ⟨⟨99840000000,101120000000⟩,⟨174080000000,176640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16770 : p4_16770.accept 4 ⟨⟨101120000000,102400000000⟩,⟨174080000000,176640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16758_16782 : f4_16758_16782.accept 4 ⟨⟨99840000000,102400000000⟩,⟨174080000000,176640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16758 done_p4_16770 (by decide +kernel)
theorem done_p4_16786 : p4_16786.accept 4 ⟨⟨99840000000,102400000000⟩,⟨176640000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16758_16793 : f4_16758_16793.accept 4 ⟨⟨99840000000,102400000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_16758_16782 done_p4_16786 (by decide +kernel)
theorem done_f4_16732_16793 : f4_16732_16793.accept 4 ⟨⟨97280000000,102400000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16732 done_f4_16758_16793 (by decide +kernel)
theorem done_p4_16798 : p4_16798.accept 4 ⟨⟨97280000000,99840000000⟩,⟨179200000000,181760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16810 : p4_16810.accept 4 ⟨⟨97280000000,99840000000⟩,⟨181760000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16798_16825 : f4_16798_16825.accept 4 ⟨⟨97280000000,99840000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16798 done_p4_16810 (by decide +kernel)
theorem done_p4_16829 : p4_16829.accept 4 ⟨⟨99840000000,102400000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16798_16842 : f4_16798_16842.accept 4 ⟨⟨97280000000,102400000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_16798_16825 done_p4_16829 (by decide +kernel)
theorem done_f4_16732_16842 : f4_16732_16842.accept 4 ⟨⟨97280000000,102400000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_16732_16793 done_f4_16798_16842 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
