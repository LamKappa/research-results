import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_3542 : p3_3542.accept 3 ⟨⟨35840000000,38400000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3557 : p3_3557.accept 3 ⟨⟨35840000000,38400000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3542_3568 : f3_3542_3568.accept 3 ⟨⟨35840000000,38400000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3542 done_p3_3557 (by decide +kernel)
theorem done_p3_3573 : p3_3573.accept 3 ⟨⟨38400000000,39680000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3586 : p3_3586.accept 3 ⟨⟨39680000000,40960000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3573_3598 : f3_3573_3598.accept 3 ⟨⟨38400000000,40960000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3573 done_p3_3586 (by decide +kernel)
theorem done_p3_3601 : p3_3601.accept 3 ⟨⟨38400000000,40960000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3573_3607 : f3_3573_3607.accept 3 ⟨⟨38400000000,40960000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3573_3598 done_p3_3601 (by decide +kernel)
theorem done_f3_3542_3607 : f3_3542_3607.accept 3 ⟨⟨35840000000,40960000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3542_3568 done_f3_3573_3607 (by decide +kernel)
theorem done_p3_3613 : p3_3613.accept 3 ⟨⟨35840000000,38400000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3628 : p3_3628.accept 3 ⟨⟨35840000000,38400000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3613_3639 : f3_3613_3639.accept 3 ⟨⟨35840000000,38400000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3613 done_p3_3628 (by decide +kernel)
theorem done_p3_3644 : p3_3644.accept 3 ⟨⟨38400000000,40960000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3659 : p3_3659.accept 3 ⟨⟨38400000000,40960000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3644_3672 : f3_3644_3672.accept 3 ⟨⟨38400000000,40960000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3644 done_p3_3659 (by decide +kernel)
theorem done_f3_3613_3672 : f3_3613_3672.accept 3 ⟨⟨35840000000,40960000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3613_3639 done_f3_3644_3672 (by decide +kernel)
theorem done_f3_3542_3672 : f3_3542_3672.accept 3 ⟨⟨35840000000,40960000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3542_3607 done_f3_3613_3672 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
