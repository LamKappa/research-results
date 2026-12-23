import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_2857 : p2_2857.accept 2 ⟨⟨71680000000,76800000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2881 : p2_2881.accept 2 ⟨⟨71680000000,76800000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2857_2895 : f2_2857_2895.accept 2 ⟨⟨71680000000,76800000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2857 done_p2_2881 (by decide +kernel)
theorem done_p2_2900 : p2_2900.accept 2 ⟨⟨76800000000,81920000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2925 : p2_2925.accept 2 ⟨⟨76800000000,81920000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2900_2944 : f2_2900_2944.accept 2 ⟨⟨76800000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2900 done_p2_2925 (by decide +kernel)
theorem done_f2_2857_2944 : f2_2857_2944.accept 2 ⟨⟨71680000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2857_2895 done_f2_2900_2944 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
