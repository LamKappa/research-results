import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_702 : p3_702.accept 3 ⟨⟨10240000000,15360000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_717 : p3_717.accept 3 ⟨⟨10240000000,15360000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_702_728 : f3_702_728.accept 3 ⟨⟨10240000000,15360000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_702 done_p3_717 (by decide +kernel)
theorem done_p3_733 : p3_733.accept 3 ⟨⟨15360000000,20480000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_748 : p3_748.accept 3 ⟨⟨15360000000,20480000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_733_759 : f3_733_759.accept 3 ⟨⟨15360000000,20480000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_733 done_p3_748 (by decide +kernel)
theorem done_f3_702_759 : f3_702_759.accept 3 ⟨⟨10240000000,20480000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_702_728 done_f3_733_759 (by decide +kernel)
theorem done_p3_765 : p3_765.accept 3 ⟨⟨10240000000,15360000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_780 : p3_780.accept 3 ⟨⟨10240000000,15360000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_765_791 : f3_765_791.accept 3 ⟨⟨10240000000,15360000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_765 done_p3_780 (by decide +kernel)
theorem done_p3_796 : p3_796.accept 3 ⟨⟨15360000000,20480000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_811 : p3_811.accept 3 ⟨⟨15360000000,20480000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_796_822 : f3_796_822.accept 3 ⟨⟨15360000000,20480000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_796 done_p3_811 (by decide +kernel)
theorem done_f3_765_822 : f3_765_822.accept 3 ⟨⟨10240000000,20480000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_765_791 done_f3_796_822 (by decide +kernel)
theorem done_f3_702_822 : f3_702_822.accept 3 ⟨⟨10240000000,20480000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_702_759 done_f3_765_822 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
