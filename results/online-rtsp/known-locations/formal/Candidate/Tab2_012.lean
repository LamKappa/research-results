import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_1410 : p2_1410.accept 2 ⟨⟨71680000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1426 : p2_1426.accept 2 ⟨⟨71680000000,76800000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1436 : p2_1436.accept 2 ⟨⟨71680000000,76800000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1426_1451 : f2_1426_1451.accept 2 ⟨⟨71680000000,76800000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1426 done_p2_1436 (by decide +kernel)
theorem done_p2_1454 : p2_1454.accept 2 ⟨⟨76800000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1426_1470 : f2_1426_1470.accept 2 ⟨⟨71680000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1426_1451 done_p2_1454 (by decide +kernel)
theorem done_f2_1410_1470 : f2_1410_1470.accept 2 ⟨⟨71680000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1410 done_f2_1426_1470 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
