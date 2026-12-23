import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_10979 : p1_10979.accept 1 ⟨⟨102400000000,107520000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10995 : p1_10995.accept 1 ⟨⟨107520000000,112640000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10979_11007 : f1_10979_11007.accept 1 ⟨⟨102400000000,112640000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_10979 done_p1_10995 (by decide +kernel)
theorem done_p1_11011 : p1_11011.accept 1 ⟨⟨102400000000,112640000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10979_11022 : f1_10979_11022.accept 1 ⟨⟨102400000000,112640000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10979_11007 done_p1_11011 (by decide +kernel)
theorem done_p1_11028 : p1_11028.accept 1 ⟨⟨112640000000,117760000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11045 : p1_11045.accept 1 ⟨⟨117760000000,122880000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11028_11066 : f1_11028_11066.accept 1 ⟨⟨112640000000,122880000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11028 done_p1_11045 (by decide +kernel)
theorem done_p1_11071 : p1_11071.accept 1 ⟨⟨112640000000,122880000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11028_11083 : f1_11028_11083.accept 1 ⟨⟨112640000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11028_11066 done_p1_11071 (by decide +kernel)
theorem done_f1_10979_11083 : f1_10979_11083.accept 1 ⟨⟨102400000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10979_11022 done_f1_11028_11083 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
