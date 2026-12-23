import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_12535 : p5_12535.accept 5 ⟨⟨71680000000,76800000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12558 : p5_12558.accept 5 ⟨⟨71680000000,76800000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12535_12569 : f5_12535_12569.accept 5 ⟨⟨71680000000,76800000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12535 done_p5_12558 (by decide +kernel)
theorem done_p5_12573 : p5_12573.accept 5 ⟨⟨76800000000,81920000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12588 : p5_12588.accept 5 ⟨⟨76800000000,81920000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12573_12606 : f5_12573_12606.accept 5 ⟨⟨76800000000,81920000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12573 done_p5_12588 (by decide +kernel)
theorem done_f5_12535_12606 : f5_12535_12606.accept 5 ⟨⟨71680000000,81920000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12535_12569 done_f5_12573_12606 (by decide +kernel)
theorem done_p5_12612 : p5_12612.accept 5 ⟨⟨71680000000,76800000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12628 : p5_12628.accept 5 ⟨⟨71680000000,76800000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12612_12650 : f5_12612_12650.accept 5 ⟨⟨71680000000,76800000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12612 done_p5_12628 (by decide +kernel)
theorem done_p5_12655 : p5_12655.accept 5 ⟨⟨76800000000,81920000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12670 : p5_12670.accept 5 ⟨⟨76800000000,81920000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12655_12691 : f5_12655_12691.accept 5 ⟨⟨76800000000,81920000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12655 done_p5_12670 (by decide +kernel)
theorem done_f5_12612_12691 : f5_12612_12691.accept 5 ⟨⟨71680000000,81920000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12612_12650 done_f5_12655_12691 (by decide +kernel)
theorem done_f5_12535_12691 : f5_12535_12691.accept 5 ⟨⟨71680000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_12535_12606 done_f5_12612_12691 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
