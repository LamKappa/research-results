import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_2366 : p2_2366.accept 2 ⟨⟨71680000000,76800000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2385 : p2_2385.accept 2 ⟨⟨71680000000,76800000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2366_2403 : f2_2366_2403.accept 2 ⟨⟨71680000000,76800000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2366 done_p2_2385 (by decide +kernel)
theorem done_p2_2409 : p2_2409.accept 2 ⟨⟨76800000000,79360000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2424 : p2_2424.accept 2 ⟨⟨79360000000,81920000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2409_2437 : f2_2409_2437.accept 2 ⟨⟨76800000000,81920000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2409 done_p2_2424 (by decide +kernel)
theorem done_p2_2442 : p2_2442.accept 2 ⟨⟨76800000000,79360000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2459 : p2_2459.accept 2 ⟨⟨79360000000,81920000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2442_2472 : f2_2442_2472.accept 2 ⟨⟨76800000000,81920000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2442 done_p2_2459 (by decide +kernel)
theorem done_f2_2409_2472 : f2_2409_2472.accept 2 ⟨⟨76800000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2409_2437 done_f2_2442_2472 (by decide +kernel)
theorem done_f2_2366_2472 : f2_2366_2472.accept 2 ⟨⟨71680000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2366_2403 done_f2_2409_2472 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
