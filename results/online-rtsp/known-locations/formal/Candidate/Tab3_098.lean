import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_12619 : p3_12619.accept 3 ⟨⟨61440000000,66560000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12638 : p3_12638.accept 3 ⟨⟨61440000000,66560000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12619_12649 : f3_12619_12649.accept 3 ⟨⟨61440000000,66560000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12619 done_p3_12638 (by decide +kernel)
theorem done_p3_12655 : p3_12655.accept 3 ⟨⟨66560000000,71680000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12677 : p3_12677.accept 3 ⟨⟨66560000000,71680000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12655_12688 : f3_12655_12688.accept 3 ⟨⟨66560000000,71680000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12655 done_p3_12677 (by decide +kernel)
theorem done_f3_12619_12688 : f3_12619_12688.accept 3 ⟨⟨61440000000,71680000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12619_12649 done_f3_12655_12688 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
