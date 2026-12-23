import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_9324 : p4_9324.accept 4 ⟨⟨71680000000,76800000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9342 : p4_9342.accept 4 ⟨⟨71680000000,76800000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9324_9364 : f4_9324_9364.accept 4 ⟨⟨71680000000,76800000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9324 done_p4_9342 (by decide +kernel)
theorem done_p4_9369 : p4_9369.accept 4 ⟨⟨76800000000,81920000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9384 : p4_9384.accept 4 ⟨⟨76800000000,81920000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9369_9395 : f4_9369_9395.accept 4 ⟨⟨76800000000,81920000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9369 done_p4_9384 (by decide +kernel)
theorem done_f4_9324_9395 : f4_9324_9395.accept 4 ⟨⟨71680000000,81920000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9324_9364 done_f4_9369_9395 (by decide +kernel)
theorem done_p4_9403 : p4_9403.accept 4 ⟨⟨71680000000,76800000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9427 : p4_9427.accept 4 ⟨⟨71680000000,76800000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9403_9443 : f4_9403_9443.accept 4 ⟨⟨71680000000,76800000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9403 done_p4_9427 (by decide +kernel)
theorem done_p4_9448 : p4_9448.accept 4 ⟨⟨76800000000,81920000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9463 : p4_9463.accept 4 ⟨⟨76800000000,81920000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9448_9474 : f4_9448_9474.accept 4 ⟨⟨76800000000,81920000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9448 done_p4_9463 (by decide +kernel)
theorem done_f4_9403_9474 : f4_9403_9474.accept 4 ⟨⟨71680000000,81920000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9403_9443 done_f4_9448_9474 (by decide +kernel)
theorem done_f4_9324_9474 : f4_9324_9474.accept 4 ⟨⟨71680000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_9324_9395 done_f4_9403_9474 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
