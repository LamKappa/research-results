import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_10244 : p3_10244.accept 3 ⟨⟨71680000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10272 : p3_10272.accept 3 ⟨⟨71680000000,76800000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10285 : p3_10285.accept 3 ⟨⟨71680000000,76800000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10272_10298 : f3_10272_10298.accept 3 ⟨⟨71680000000,76800000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10272 done_p3_10285 (by decide +kernel)
theorem done_p3_10302 : p3_10302.accept 3 ⟨⟨76800000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10272_10321 : f3_10272_10321.accept 3 ⟨⟨71680000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10272_10298 done_p3_10302 (by decide +kernel)
theorem done_f3_10244_10321 : f3_10244_10321.accept 3 ⟨⟨71680000000,81920000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10244 done_f3_10272_10321 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
