import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_14987 : p5_14987.accept 5 ⟨⟨71680000000,74240000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15002 : p5_15002.accept 5 ⟨⟨71680000000,74240000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14987_15013 : f5_14987_15013.accept 5 ⟨⟨71680000000,74240000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14987 done_p5_15002 (by decide +kernel)
theorem done_p5_15018 : p5_15018.accept 5 ⟨⟨74240000000,76800000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15033 : p5_15033.accept 5 ⟨⟨74240000000,76800000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15018_15044 : f5_15018_15044.accept 5 ⟨⟨74240000000,76800000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15018 done_p5_15033 (by decide +kernel)
theorem done_f5_14987_15044 : f5_14987_15044.accept 5 ⟨⟨71680000000,76800000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14987_15013 done_f5_15018_15044 (by decide +kernel)
theorem done_p5_15050 : p5_15050.accept 5 ⟨⟨71680000000,74240000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15065 : p5_15065.accept 5 ⟨⟨71680000000,74240000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15050_15076 : f5_15050_15076.accept 5 ⟨⟨71680000000,74240000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15050 done_p5_15065 (by decide +kernel)
theorem done_p5_15081 : p5_15081.accept 5 ⟨⟨74240000000,76800000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15096 : p5_15096.accept 5 ⟨⟨74240000000,76800000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15081_15107 : f5_15081_15107.accept 5 ⟨⟨74240000000,76800000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15081 done_p5_15096 (by decide +kernel)
theorem done_f5_15050_15107 : f5_15050_15107.accept 5 ⟨⟨71680000000,76800000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15050_15076 done_f5_15081_15107 (by decide +kernel)
theorem done_f5_14987_15107 : f5_14987_15107.accept 5 ⟨⟨71680000000,76800000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14987_15044 done_f5_15050_15107 (by decide +kernel)
theorem done_p5_15113 : p5_15113.accept 5 ⟨⟨76800000000,81920000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15132 : p5_15132.accept 5 ⟨⟨76800000000,79360000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15150 : p5_15150.accept 5 ⟨⟨79360000000,81920000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15132_15158 : f5_15132_15158.accept 5 ⟨⟨76800000000,81920000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_15132 done_p5_15150 (by decide +kernel)
theorem done_f5_15113_15158 : f5_15113_15158.accept 5 ⟨⟨76800000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15113 done_f5_15132_15158 (by decide +kernel)
theorem done_f5_14987_15158 : f5_14987_15158.accept 5 ⟨⟨71680000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14987_15107 done_f5_15113_15158 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
