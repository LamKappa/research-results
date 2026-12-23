import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_7450 : p5_7450.accept 5 ⟨⟨30720000000,33280000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7465 : p5_7465.accept 5 ⟨⟨30720000000,33280000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7450_7476 : f5_7450_7476.accept 5 ⟨⟨30720000000,33280000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7450 done_p5_7465 (by decide +kernel)
theorem done_p5_7481 : p5_7481.accept 5 ⟨⟨33280000000,35840000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7496 : p5_7496.accept 5 ⟨⟨33280000000,35840000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7481_7507 : f5_7481_7507.accept 5 ⟨⟨33280000000,35840000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7481 done_p5_7496 (by decide +kernel)
theorem done_f5_7450_7507 : f5_7450_7507.accept 5 ⟨⟨30720000000,35840000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7450_7476 done_f5_7481_7507 (by decide +kernel)
theorem done_p5_7513 : p5_7513.accept 5 ⟨⟨30720000000,33280000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7528 : p5_7528.accept 5 ⟨⟨30720000000,33280000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7513_7539 : f5_7513_7539.accept 5 ⟨⟨30720000000,33280000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7513 done_p5_7528 (by decide +kernel)
theorem done_p5_7544 : p5_7544.accept 5 ⟨⟨33280000000,35840000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7559 : p5_7559.accept 5 ⟨⟨33280000000,35840000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7544_7570 : f5_7544_7570.accept 5 ⟨⟨33280000000,35840000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7544 done_p5_7559 (by decide +kernel)
theorem done_f5_7513_7570 : f5_7513_7570.accept 5 ⟨⟨30720000000,35840000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7513_7539 done_f5_7544_7570 (by decide +kernel)
theorem done_f5_7450_7570 : f5_7450_7570.accept 5 ⟨⟨30720000000,35840000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7450_7507 done_f5_7513_7570 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
