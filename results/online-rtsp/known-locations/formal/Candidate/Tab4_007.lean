import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_986 : p4_986.accept 4 ⟨⟨20480000000,30720000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_999 : p4_999.accept 4 ⟨⟨20480000000,30720000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_986_1012 : f4_986_1012.accept 4 ⟨⟨20480000000,30720000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_986 done_p4_999 (by decide +kernel)
theorem done_p4_1017 : p4_1017.accept 4 ⟨⟨30720000000,35840000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1032 : p4_1032.accept 4 ⟨⟨35840000000,40960000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1017_1048 : f4_1017_1048.accept 4 ⟨⟨30720000000,40960000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1017 done_p4_1032 (by decide +kernel)
theorem done_p4_1052 : p4_1052.accept 4 ⟨⟨30720000000,35840000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1065 : p4_1065.accept 4 ⟨⟨35840000000,40960000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1052_1081 : f4_1052_1081.accept 4 ⟨⟨30720000000,40960000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1052 done_p4_1065 (by decide +kernel)
theorem done_f4_1017_1081 : f4_1017_1081.accept 4 ⟨⟨30720000000,40960000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1017_1048 done_f4_1052_1081 (by decide +kernel)
theorem done_f4_986_1081 : f4_986_1081.accept 4 ⟨⟨20480000000,40960000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_986_1012 done_f4_1017_1081 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
