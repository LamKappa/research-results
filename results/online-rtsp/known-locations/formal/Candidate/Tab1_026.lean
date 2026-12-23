import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_3187 : p1_3187.accept 1 ⟨⟨30720000000,33280000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3204 : p1_3204.accept 1 ⟨⟨30720000000,32000000000⟩,⟨33280000000,34560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3218 : p1_3218.accept 1 ⟨⟨30720000000,32000000000⟩,⟨34560000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3204_3234 : f1_3204_3234.accept 1 ⟨⟨30720000000,32000000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3204 done_p1_3218 (by decide +kernel)
theorem done_p1_3238 : p1_3238.accept 1 ⟨⟨32000000000,33280000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3204_3253 : f1_3204_3253.accept 1 ⟨⟨30720000000,33280000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3204_3234 done_p1_3238 (by decide +kernel)
theorem done_f1_3187_3253 : f1_3187_3253.accept 1 ⟨⟨30720000000,33280000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3187 done_f1_3204_3253 (by decide +kernel)
theorem done_p1_3257 : p1_3257.accept 1 ⟨⟨33280000000,35840000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3187_3276 : f1_3187_3276.accept 1 ⟨⟨30720000000,35840000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3187_3253 done_p1_3257 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
