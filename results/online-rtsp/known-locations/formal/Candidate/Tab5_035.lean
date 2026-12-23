import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_4378 : p5_4378.accept 5 ⟨⟨10240000000,15360000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4393 : p5_4393.accept 5 ⟨⟨15360000000,20480000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4378_4402 : f5_4378_4402.accept 5 ⟨⟨10240000000,20480000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_4378 done_p5_4393 (by decide +kernel)
theorem done_p5_4407 : p5_4407.accept 5 ⟨⟨10240000000,20480000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4378_4425 : f5_4378_4425.accept 5 ⟨⟨10240000000,20480000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_4378_4402 done_p5_4407 (by decide +kernel)
theorem done_p5_4431 : p5_4431.accept 5 ⟨⟨10240000000,20480000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4450 : p5_4450.accept 5 ⟨⟨10240000000,20480000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4431_4462 : f5_4431_4462.accept 5 ⟨⟨10240000000,20480000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4431 done_p5_4450 (by decide +kernel)
theorem done_f5_4378_4462 : f5_4378_4462.accept 5 ⟨⟨10240000000,20480000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_4378_4425 done_f5_4431_4462 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
