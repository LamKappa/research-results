import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_10332 : p1_10332.accept 1 ⟨⟨61440000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10347 : p1_10347.accept 1 ⟨⟨61440000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10332_10358 : f1_10332_10358.accept 1 ⟨⟨61440000000,71680000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10332 done_p1_10347 (by decide +kernel)
theorem done_p1_10364 : p1_10364.accept 1 ⟨⟨71680000000,76800000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10378 : p1_10378.accept 1 ⟨⟨76800000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10364_10392 : f1_10364_10392.accept 1 ⟨⟨71680000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_10364 done_p1_10378 (by decide +kernel)
theorem done_p1_10396 : p1_10396.accept 1 ⟨⟨71680000000,81920000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10364_10405 : f1_10364_10405.accept 1 ⟨⟨71680000000,81920000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10364_10392 done_p1_10396 (by decide +kernel)
theorem done_f1_10332_10405 : f1_10332_10405.accept 1 ⟨⟨61440000000,81920000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10332_10358 done_f1_10364_10405 (by decide +kernel)
theorem done_p1_10411 : p1_10411.accept 1 ⟨⟨61440000000,71680000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10428 : p1_10428.accept 1 ⟨⟨61440000000,71680000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10411_10435 : f1_10411_10435.accept 1 ⟨⟨61440000000,71680000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10411 done_p1_10428 (by decide +kernel)
theorem done_p1_10440 : p1_10440.accept 1 ⟨⟨71680000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10411_10450 : f1_10411_10450.accept 1 ⟨⟨61440000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10411_10435 done_p1_10440 (by decide +kernel)
theorem done_f1_10332_10450 : f1_10332_10450.accept 1 ⟨⟨61440000000,81920000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10332_10405 done_f1_10411_10450 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
