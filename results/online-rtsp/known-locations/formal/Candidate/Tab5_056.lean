import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_6939 : p5_6939.accept 5 ⟨⟨20480000000,23040000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6954 : p5_6954.accept 5 ⟨⟨20480000000,23040000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6939_6965 : f5_6939_6965.accept 5 ⟨⟨20480000000,23040000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6939 done_p5_6954 (by decide +kernel)
theorem done_p5_6970 : p5_6970.accept 5 ⟨⟨23040000000,25600000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6985 : p5_6985.accept 5 ⟨⟨23040000000,25600000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6970_6996 : f5_6970_6996.accept 5 ⟨⟨23040000000,25600000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6970 done_p5_6985 (by decide +kernel)
theorem done_f5_6939_6996 : f5_6939_6996.accept 5 ⟨⟨20480000000,25600000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6939_6965 done_f5_6970_6996 (by decide +kernel)
theorem done_p5_7002 : p5_7002.accept 5 ⟨⟨20480000000,23040000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7017 : p5_7017.accept 5 ⟨⟨20480000000,23040000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7002_7028 : f5_7002_7028.accept 5 ⟨⟨20480000000,23040000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7002 done_p5_7017 (by decide +kernel)
theorem done_p5_7033 : p5_7033.accept 5 ⟨⟨23040000000,25600000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7048 : p5_7048.accept 5 ⟨⟨23040000000,25600000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7033_7059 : f5_7033_7059.accept 5 ⟨⟨23040000000,25600000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7033 done_p5_7048 (by decide +kernel)
theorem done_f5_7002_7059 : f5_7002_7059.accept 5 ⟨⟨20480000000,25600000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7002_7028 done_f5_7033_7059 (by decide +kernel)
theorem done_f5_6939_7059 : f5_6939_7059.accept 5 ⟨⟨20480000000,25600000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_6939_6996 done_f5_7002_7059 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
