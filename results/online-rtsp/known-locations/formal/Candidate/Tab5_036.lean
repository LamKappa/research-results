import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_4475 : p5_4475.accept 5 ⟨⟨20480000000,25600000000⟩,⟨0,2560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4490 : p5_4490.accept 5 ⟨⟨20480000000,25600000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4475_4501 : f5_4475_4501.accept 5 ⟨⟨20480000000,25600000000⟩,⟨0,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4475 done_p5_4490 (by decide +kernel)
theorem done_p5_4505 : p5_4505.accept 5 ⟨⟨25600000000,30720000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4475_4518 : f5_4475_4518.accept 5 ⟨⟨20480000000,30720000000⟩,⟨0,5120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4475_4501 done_p5_4505 (by decide +kernel)
theorem done_p5_4524 : p5_4524.accept 5 ⟨⟨20480000000,25600000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4539 : p5_4539.accept 5 ⟨⟨20480000000,25600000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4524_4550 : f5_4524_4550.accept 5 ⟨⟨20480000000,25600000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4524 done_p5_4539 (by decide +kernel)
theorem done_p5_4555 : p5_4555.accept 5 ⟨⟨25600000000,30720000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4524_4573 : f5_4524_4573.accept 5 ⟨⟨20480000000,30720000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4524_4550 done_p5_4555 (by decide +kernel)
theorem done_f5_4475_4573 : f5_4475_4573.accept 5 ⟨⟨20480000000,30720000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_4475_4518 done_f5_4524_4573 (by decide +kernel)
theorem done_p5_4578 : p5_4578.accept 5 ⟨⟨30720000000,40960000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4593 : p5_4593.accept 5 ⟨⟨30720000000,40960000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4578_4604 : f5_4578_4604.accept 5 ⟨⟨30720000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4578 done_p5_4593 (by decide +kernel)
theorem done_f5_4475_4604 : f5_4475_4604.accept 5 ⟨⟨20480000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4475_4573 done_f5_4578_4604 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
