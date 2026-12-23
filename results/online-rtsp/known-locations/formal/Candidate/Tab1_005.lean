import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_564 : p1_564.accept 1 ⟨⟨10240000000,20480000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_590 : p1_590.accept 1 ⟨⟨10240000000,15360000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_605 : p1_605.accept 1 ⟨⟨10240000000,15360000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_590_616 : f1_590_616.accept 1 ⟨⟨10240000000,15360000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_590 done_p1_605 (by decide +kernel)
theorem done_p1_620 : p1_620.accept 1 ⟨⟨15360000000,20480000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_590_637 : f1_590_637.accept 1 ⟨⟨10240000000,20480000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_590_616 done_p1_620 (by decide +kernel)
theorem done_f1_564_637 : f1_564_637.accept 1 ⟨⟨10240000000,20480000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_564 done_f1_590_637 (by decide +kernel)
theorem done_p1_643 : p1_643.accept 1 ⟨⟨10240000000,15360000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_660 : p1_660.accept 1 ⟨⟨10240000000,15360000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_643_679 : f1_643_679.accept 1 ⟨⟨10240000000,15360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_643 done_p1_660 (by decide +kernel)
theorem done_p1_684 : p1_684.accept 1 ⟨⟨15360000000,20480000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_699 : p1_699.accept 1 ⟨⟨15360000000,17920000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_714 : p1_714.accept 1 ⟨⟨17920000000,20480000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_699_724 : f1_699_724.accept 1 ⟨⟨15360000000,20480000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_699 done_p1_714 (by decide +kernel)
theorem done_f1_684_724 : f1_684_724.accept 1 ⟨⟨15360000000,20480000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_684 done_f1_699_724 (by decide +kernel)
theorem done_f1_643_724 : f1_643_724.accept 1 ⟨⟨10240000000,20480000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_643_679 done_f1_684_724 (by decide +kernel)
theorem done_f1_564_724 : f1_564_724.accept 1 ⟨⟨10240000000,20480000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_564_637 done_f1_643_724 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
