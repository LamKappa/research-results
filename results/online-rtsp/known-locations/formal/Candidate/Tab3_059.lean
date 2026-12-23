import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_7567 : p3_7567.accept 3 ⟨⟨40960000000,43520000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7584 : p3_7584.accept 3 ⟨⟨40960000000,43520000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7567_7597 : f3_7567_7597.accept 3 ⟨⟨40960000000,43520000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7567 done_p3_7584 (by decide +kernel)
theorem done_p3_7602 : p3_7602.accept 3 ⟨⟨43520000000,46080000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7619 : p3_7619.accept 3 ⟨⟨43520000000,46080000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7602_7630 : f3_7602_7630.accept 3 ⟨⟨43520000000,46080000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7602 done_p3_7619 (by decide +kernel)
theorem done_f3_7567_7630 : f3_7567_7630.accept 3 ⟨⟨40960000000,46080000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7567_7597 done_f3_7602_7630 (by decide +kernel)
theorem done_p3_7635 : p3_7635.accept 3 ⟨⟨40960000000,43520000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7657 : p3_7657.accept 3 ⟨⟨43520000000,46080000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7672 : p3_7672.accept 3 ⟨⟨43520000000,46080000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7657_7683 : f3_7657_7683.accept 3 ⟨⟨43520000000,46080000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7657 done_p3_7672 (by decide +kernel)
theorem done_f3_7635_7683 : f3_7635_7683.accept 3 ⟨⟨40960000000,46080000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7635 done_f3_7657_7683 (by decide +kernel)
theorem done_f3_7567_7683 : f3_7567_7683.accept 3 ⟨⟨40960000000,46080000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7567_7630 done_f3_7635_7683 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
