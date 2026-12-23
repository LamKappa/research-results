import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_15567 : p3_15567.accept 3 ⟨⟨81920000000,92160000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15590 : p3_15590.accept 3 ⟨⟨81920000000,92160000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15567_15600 : f3_15567_15600.accept 3 ⟨⟨81920000000,92160000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15567 done_p3_15590 (by decide +kernel)
theorem done_p3_15605 : p3_15605.accept 3 ⟨⟨92160000000,97280000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15614 : p3_15614.accept 3 ⟨⟨97280000000,102400000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15605_15632 : f3_15605_15632.accept 3 ⟨⟨92160000000,102400000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15605 done_p3_15614 (by decide +kernel)
theorem done_p3_15636 : p3_15636.accept 3 ⟨⟨92160000000,97280000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15643 : p3_15643.accept 3 ⟨⟨97280000000,102400000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15636_15663 : f3_15636_15663.accept 3 ⟨⟨92160000000,102400000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15636 done_p3_15643 (by decide +kernel)
theorem done_f3_15605_15663 : f3_15605_15663.accept 3 ⟨⟨92160000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15605_15632 done_f3_15636_15663 (by decide +kernel)
theorem done_f3_15567_15663 : f3_15567_15663.accept 3 ⟨⟨81920000000,102400000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15567_15600 done_f3_15605_15663 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
