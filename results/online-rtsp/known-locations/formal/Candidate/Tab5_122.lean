import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_15592 : p5_15592.accept 5 ⟨⟨71680000000,74240000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15617 : p5_15617.accept 5 ⟨⟨74240000000,76800000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15592_15629 : f5_15592_15629.accept 5 ⟨⟨71680000000,76800000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_15592 done_p5_15617 (by decide +kernel)
theorem done_p5_15634 : p5_15634.accept 5 ⟨⟨71680000000,76800000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15592_15652 : f5_15592_15652.accept 5 ⟨⟨71680000000,76800000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_15592_15629 done_p5_15634 (by decide +kernel)
theorem done_p5_15658 : p5_15658.accept 5 ⟨⟨76800000000,81920000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15680 : p5_15680.accept 5 ⟨⟨76800000000,81920000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15658_15691 : f5_15658_15691.accept 5 ⟨⟨76800000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15658 done_p5_15680 (by decide +kernel)
theorem done_f5_15592_15691 : f5_15592_15691.accept 5 ⟨⟨71680000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15592_15652 done_f5_15658_15691 (by decide +kernel)
theorem done_p5_15697 : p5_15697.accept 5 ⟨⟨71680000000,76800000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15712 : p5_15712.accept 5 ⟨⟨71680000000,76800000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15697_15723 : f5_15697_15723.accept 5 ⟨⟨71680000000,76800000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15697 done_p5_15712 (by decide +kernel)
theorem done_p5_15728 : p5_15728.accept 5 ⟨⟨76800000000,81920000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15743 : p5_15743.accept 5 ⟨⟨76800000000,81920000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15728_15754 : f5_15728_15754.accept 5 ⟨⟨76800000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15728 done_p5_15743 (by decide +kernel)
theorem done_f5_15697_15754 : f5_15697_15754.accept 5 ⟨⟨71680000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15697_15723 done_f5_15728_15754 (by decide +kernel)
theorem done_f5_15592_15754 : f5_15592_15754.accept 5 ⟨⟨71680000000,81920000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_15592_15691 done_f5_15697_15754 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
