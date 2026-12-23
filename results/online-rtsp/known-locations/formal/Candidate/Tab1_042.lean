import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_4947 : p1_4947.accept 1 ⟨⟨30720000000,35840000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4961 : p1_4961.accept 1 ⟨⟨30720000000,35840000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4947_4971 : f1_4947_4971.accept 1 ⟨⟨30720000000,35840000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4947 done_p1_4961 (by decide +kernel)
theorem done_p1_4976 : p1_4976.accept 1 ⟨⟨35840000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4947_4998 : f1_4947_4998.accept 1 ⟨⟨30720000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4947_4971 done_p1_4976 (by decide +kernel)
theorem done_p1_5004 : p1_5004.accept 1 ⟨⟨30720000000,35840000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5019 : p1_5019.accept 1 ⟨⟨30720000000,35840000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5004_5028 : f1_5004_5028.accept 1 ⟨⟨30720000000,35840000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5004 done_p1_5019 (by decide +kernel)
theorem done_p1_5033 : p1_5033.accept 1 ⟨⟨35840000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5004_5053 : f1_5004_5053.accept 1 ⟨⟨30720000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5004_5028 done_p1_5033 (by decide +kernel)
theorem done_f1_4947_5053 : f1_4947_5053.accept 1 ⟨⟨30720000000,40960000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4947_4998 done_f1_5004_5053 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
