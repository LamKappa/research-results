import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_3364 : p4_3364.accept 4 ⟨⟨40960000000,46080000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3389 : p4_3389.accept 4 ⟨⟨40960000000,46080000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3364_3400 : f4_3364_3400.accept 4 ⟨⟨40960000000,46080000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3364 done_p4_3389 (by decide +kernel)
theorem done_p4_3408 : p4_3408.accept 4 ⟨⟨46080000000,48640000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3427 : p4_3427.accept 4 ⟨⟨46080000000,47360000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3438 : p4_3438.accept 4 ⟨⟨47360000000,48640000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3427_3455 : f4_3427_3455.accept 4 ⟨⟨46080000000,48640000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3427 done_p4_3438 (by decide +kernel)
theorem done_f4_3408_3455 : f4_3408_3455.accept 4 ⟨⟨46080000000,48640000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3408 done_f4_3427_3455 (by decide +kernel)
theorem done_p4_3459 : p4_3459.accept 4 ⟨⟨48640000000,51200000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3408_3468 : f4_3408_3468.accept 4 ⟨⟨46080000000,51200000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_3408_3455 done_p4_3459 (by decide +kernel)
theorem done_p4_3473 : p4_3473.accept 4 ⟨⟨46080000000,48640000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3500 : p4_3500.accept 4 ⟨⟨48640000000,49920000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3520 : p4_3520.accept 4 ⟨⟨49920000000,51200000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3500_3524 : f4_3500_3524.accept 4 ⟨⟨48640000000,51200000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3500 done_p4_3520 (by decide +kernel)
theorem done_p4_3530 : p4_3530.accept 4 ⟨⟨48640000000,51200000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3500_3549 : f4_3500_3549.accept 4 ⟨⟨48640000000,51200000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_3500_3524 done_p4_3530 (by decide +kernel)
theorem done_f4_3473_3549 : f4_3473_3549.accept 4 ⟨⟨46080000000,51200000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3473 done_f4_3500_3549 (by decide +kernel)
theorem done_f4_3408_3549 : f4_3408_3549.accept 4 ⟨⟨46080000000,51200000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_3408_3468 done_f4_3473_3549 (by decide +kernel)
theorem done_f4_3364_3549 : f4_3364_3549.accept 4 ⟨⟨40960000000,51200000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_3364_3400 done_f4_3408_3549 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
