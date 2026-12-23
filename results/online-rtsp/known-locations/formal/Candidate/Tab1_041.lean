import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_4822 : p1_4822.accept 1 ⟨⟨20480000000,25600000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4837 : p1_4837.accept 1 ⟨⟨20480000000,25600000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4822_4848 : f1_4822_4848.accept 1 ⟨⟨20480000000,25600000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4822 done_p1_4837 (by decide +kernel)
theorem done_p1_4853 : p1_4853.accept 1 ⟨⟨25600000000,30720000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4868 : p1_4868.accept 1 ⟨⟨25600000000,30720000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4853_4879 : f1_4853_4879.accept 1 ⟨⟨25600000000,30720000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4853 done_p1_4868 (by decide +kernel)
theorem done_f1_4822_4879 : f1_4822_4879.accept 1 ⟨⟨20480000000,30720000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4822_4848 done_f1_4853_4879 (by decide +kernel)
theorem done_p1_4885 : p1_4885.accept 1 ⟨⟨20480000000,25600000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4900 : p1_4900.accept 1 ⟨⟨20480000000,25600000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4885_4911 : f1_4885_4911.accept 1 ⟨⟨20480000000,25600000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4885 done_p1_4900 (by decide +kernel)
theorem done_p1_4916 : p1_4916.accept 1 ⟨⟨25600000000,30720000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4931 : p1_4931.accept 1 ⟨⟨25600000000,30720000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4916_4940 : f1_4916_4940.accept 1 ⟨⟨25600000000,30720000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4916 done_p1_4931 (by decide +kernel)
theorem done_f1_4885_4940 : f1_4885_4940.accept 1 ⟨⟨20480000000,30720000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4885_4911 done_f1_4916_4940 (by decide +kernel)
theorem done_f1_4822_4940 : f1_4822_4940.accept 1 ⟨⟨20480000000,30720000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4822_4879 done_f1_4885_4940 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
