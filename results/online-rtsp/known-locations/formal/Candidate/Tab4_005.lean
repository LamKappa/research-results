import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_769 : p4_769.accept 4 ⟨⟨20480000000,30720000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_788 : p4_788.accept 4 ⟨⟨20480000000,30720000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_769_799 : f4_769_799.accept 4 ⟨⟨20480000000,30720000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_769 done_p4_788 (by decide +kernel)
theorem done_p4_804 : p4_804.accept 4 ⟨⟨30720000000,35840000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_823 : p4_823.accept 4 ⟨⟨35840000000,40960000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_804_839 : f4_804_839.accept 4 ⟨⟨30720000000,40960000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_804 done_p4_823 (by decide +kernel)
theorem done_p4_843 : p4_843.accept 4 ⟨⟨30720000000,35840000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_862 : p4_862.accept 4 ⟨⟨35840000000,40960000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_843_878 : f4_843_878.accept 4 ⟨⟨30720000000,40960000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_843 done_p4_862 (by decide +kernel)
theorem done_f4_804_878 : f4_804_878.accept 4 ⟨⟨30720000000,40960000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_804_839 done_f4_843_878 (by decide +kernel)
theorem done_f4_769_878 : f4_769_878.accept 4 ⟨⟨20480000000,40960000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_769_799 done_f4_804_878 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
