import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_1348 : p2_1348.accept 2 ⟨⟨66560000000,71680000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1369 : p2_1369.accept 2 ⟨⟨66560000000,69120000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1396 : p2_1396.accept 2 ⟨⟨69120000000,71680000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1369_1405 : f2_1369_1405.accept 2 ⟨⟨66560000000,71680000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1369 done_p2_1396 (by decide +kernel)
theorem done_f2_1348_1405 : f2_1348_1405.accept 2 ⟨⟨66560000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1348 done_f2_1369_1405 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
