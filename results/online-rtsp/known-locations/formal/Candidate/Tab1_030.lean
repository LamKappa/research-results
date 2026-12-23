import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_3497 : p1_3497.accept 1 ⟨⟨35840000000,38400000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3521 : p1_3521.accept 1 ⟨⟨35840000000,36480000000⟩,⟨38400000000,39680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3539 : p1_3539.accept 1 ⟨⟨36480000000,37120000000⟩,⟨38400000000,39680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3521_3545 : f1_3521_3545.accept 1 ⟨⟨35840000000,37120000000⟩,⟨38400000000,39680000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3521 done_p1_3539 (by decide +kernel)
theorem done_p1_3547 : p1_3547.accept 1 ⟨⟨35840000000,36480000000⟩,⟨39680000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3552 : p1_3552.accept 1 ⟨⟨36480000000,37120000000⟩,⟨39680000000,40320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3571 : p1_3571.accept 1 ⟨⟨36480000000,37120000000⟩,⟨40320000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3552_3586 : f1_3552_3586.accept 1 ⟨⟨36480000000,37120000000⟩,⟨39680000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3552 done_p1_3571 (by decide +kernel)
theorem done_f1_3547_3586 : f1_3547_3586.accept 1 ⟨⟨35840000000,37120000000⟩,⟨39680000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3547 done_f1_3552_3586 (by decide +kernel)
theorem done_f1_3521_3586 : f1_3521_3586.accept 1 ⟨⟨35840000000,37120000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3521_3545 done_f1_3547_3586 (by decide +kernel)
theorem done_p1_3590 : p1_3590.accept 1 ⟨⟨37120000000,38400000000⟩,⟨38400000000,39680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3601 : p1_3601.accept 1 ⟨⟨37120000000,37760000000⟩,⟨39680000000,40320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3609 : p1_3609.accept 1 ⟨⟨37120000000,37760000000⟩,⟨40320000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3601_3628 : f1_3601_3628.accept 1 ⟨⟨37120000000,37760000000⟩,⟨39680000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3601 done_p1_3609 (by decide +kernel)
theorem done_p1_3631 : p1_3631.accept 1 ⟨⟨37760000000,38400000000⟩,⟨39680000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3601_3641 : f1_3601_3641.accept 1 ⟨⟨37120000000,38400000000⟩,⟨39680000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3601_3628 done_p1_3631 (by decide +kernel)
theorem done_f1_3590_3641 : f1_3590_3641.accept 1 ⟨⟨37120000000,38400000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3590 done_f1_3601_3641 (by decide +kernel)
theorem done_f1_3521_3641 : f1_3521_3641.accept 1 ⟨⟨35840000000,38400000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3521_3586 done_f1_3590_3641 (by decide +kernel)
theorem done_f1_3497_3641 : f1_3497_3641.accept 1 ⟨⟨35840000000,38400000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3497 done_f1_3521_3641 (by decide +kernel)
theorem done_p1_3645 : p1_3645.accept 1 ⟨⟨38400000000,40960000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3497_3662 : f1_3497_3662.accept 1 ⟨⟨35840000000,40960000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3497_3641 done_p1_3645 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
