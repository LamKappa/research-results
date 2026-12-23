import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_12343 : p3_12343.accept 3 ⟨⟨71680000000,74240000000⟩,⟨133120000000,135680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12359 : p3_12359.accept 3 ⟨⟨71680000000,74240000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12343_12367 : f3_12343_12367.accept 3 ⟨⟨71680000000,74240000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12343 done_p3_12359 (by decide +kernel)
theorem done_p3_12371 : p3_12371.accept 3 ⟨⟨74240000000,76800000000⟩,⟨133120000000,135680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12386 : p3_12386.accept 3 ⟨⟨74240000000,76800000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12371_12398 : f3_12371_12398.accept 3 ⟨⟨74240000000,76800000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12371 done_p3_12386 (by decide +kernel)
theorem done_f3_12343_12398 : f3_12343_12398.accept 3 ⟨⟨71680000000,76800000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12343_12367 done_f3_12371_12398 (by decide +kernel)
theorem done_p3_12403 : p3_12403.accept 3 ⟨⟨71680000000,74240000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12415 : p3_12415.accept 3 ⟨⟨74240000000,76800000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12403_12431 : f3_12403_12431.accept 3 ⟨⟨71680000000,76800000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12403 done_p3_12415 (by decide +kernel)
theorem done_f3_12343_12431 : f3_12343_12431.accept 3 ⟨⟨71680000000,76800000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12343_12398 done_f3_12403_12431 (by decide +kernel)
theorem done_p3_12437 : p3_12437.accept 3 ⟨⟨76800000000,79360000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12452 : p3_12452.accept 3 ⟨⟨79360000000,81920000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12437_12461 : f3_12437_12461.accept 3 ⟨⟨76800000000,81920000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12437 done_p3_12452 (by decide +kernel)
theorem done_p3_12466 : p3_12466.accept 3 ⟨⟨76800000000,79360000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12485 : p3_12485.accept 3 ⟨⟨79360000000,81920000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12466_12492 : f3_12466_12492.accept 3 ⟨⟨76800000000,81920000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12466 done_p3_12485 (by decide +kernel)
theorem done_f3_12437_12492 : f3_12437_12492.accept 3 ⟨⟨76800000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12437_12461 done_f3_12466_12492 (by decide +kernel)
theorem done_f3_12343_12492 : f3_12343_12492.accept 3 ⟨⟨71680000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12343_12431 done_f3_12437_12492 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
