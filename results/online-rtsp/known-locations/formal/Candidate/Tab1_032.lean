import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_3836 : p1_3836.accept 1 ⟨⟨30720000000,33280000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3851 : p1_3851.accept 1 ⟨⟨30720000000,33280000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3836_3862 : f1_3836_3862.accept 1 ⟨⟨30720000000,33280000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3836 done_p1_3851 (by decide +kernel)
theorem done_p1_3867 : p1_3867.accept 1 ⟨⟨33280000000,35840000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3836_3887 : f1_3836_3887.accept 1 ⟨⟨30720000000,35840000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3836_3862 done_p1_3867 (by decide +kernel)
theorem done_p1_3892 : p1_3892.accept 1 ⟨⟨30720000000,33280000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3912 : p1_3912.accept 1 ⟨⟨33280000000,35840000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3927 : p1_3927.accept 1 ⟨⟨33280000000,35840000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3912_3938 : f1_3912_3938.accept 1 ⟨⟨33280000000,35840000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3912 done_p1_3927 (by decide +kernel)
theorem done_f1_3892_3938 : f1_3892_3938.accept 1 ⟨⟨30720000000,35840000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3892 done_f1_3912_3938 (by decide +kernel)
theorem done_f1_3836_3938 : f1_3836_3938.accept 1 ⟨⟨30720000000,35840000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3836_3887 done_f1_3892_3938 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
