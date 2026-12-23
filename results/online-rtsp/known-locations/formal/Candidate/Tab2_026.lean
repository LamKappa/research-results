import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_3067 : p2_3067.accept 2 ⟨⟨71680000000,76800000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3082 : p2_3082.accept 2 ⟨⟨71680000000,76800000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3067_3091 : f2_3067_3091.accept 2 ⟨⟨71680000000,76800000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3067 done_p2_3082 (by decide +kernel)
theorem done_p2_3096 : p2_3096.accept 2 ⟨⟨76800000000,81920000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3109 : p2_3109.accept 2 ⟨⟨76800000000,81920000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3096_3120 : f2_3096_3120.accept 2 ⟨⟨76800000000,81920000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3096 done_p2_3109 (by decide +kernel)
theorem done_f2_3067_3120 : f2_3067_3120.accept 2 ⟨⟨71680000000,81920000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3067_3091 done_f2_3096_3120 (by decide +kernel)
theorem done_p2_3126 : p2_3126.accept 2 ⟨⟨71680000000,76800000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3150 : p2_3150.accept 2 ⟨⟨76800000000,81920000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3126_3163 : f2_3126_3163.accept 2 ⟨⟨71680000000,81920000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3126 done_p2_3150 (by decide +kernel)
theorem done_f2_3067_3163 : f2_3067_3163.accept 2 ⟨⟨71680000000,81920000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3067_3120 done_f2_3126_3163 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
