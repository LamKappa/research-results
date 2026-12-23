import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_12370 : p5_12370.accept 5 ⟨⟨61440000000,66560000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12389 : p5_12389.accept 5 ⟨⟨61440000000,66560000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12370_12400 : f5_12370_12400.accept 5 ⟨⟨61440000000,66560000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12370 done_p5_12389 (by decide +kernel)
theorem done_p5_12406 : p5_12406.accept 5 ⟨⟨66560000000,71680000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12430 : p5_12430.accept 5 ⟨⟨66560000000,71680000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12406_12441 : f5_12406_12441.accept 5 ⟨⟨66560000000,71680000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12406 done_p5_12430 (by decide +kernel)
theorem done_f5_12370_12441 : f5_12370_12441.accept 5 ⟨⟨61440000000,71680000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12370_12400 done_f5_12406_12441 (by decide +kernel)
theorem done_p5_12447 : p5_12447.accept 5 ⟨⟨61440000000,66560000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12462 : p5_12462.accept 5 ⟨⟨61440000000,66560000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12447_12481 : f5_12447_12481.accept 5 ⟨⟨61440000000,66560000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12447 done_p5_12462 (by decide +kernel)
theorem done_p5_12486 : p5_12486.accept 5 ⟨⟨66560000000,71680000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12503 : p5_12503.accept 5 ⟨⟨66560000000,69120000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12517 : p5_12517.accept 5 ⟨⟨69120000000,71680000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12503_12528 : f5_12503_12528.accept 5 ⟨⟨66560000000,71680000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_12503 done_p5_12517 (by decide +kernel)
theorem done_f5_12486_12528 : f5_12486_12528.accept 5 ⟨⟨66560000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12486 done_f5_12503_12528 (by decide +kernel)
theorem done_f5_12447_12528 : f5_12447_12528.accept 5 ⟨⟨61440000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12447_12481 done_f5_12486_12528 (by decide +kernel)
theorem done_f5_12370_12528 : f5_12370_12528.accept 5 ⟨⟨61440000000,71680000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_12370_12441 done_f5_12447_12528 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
