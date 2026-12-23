import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_4551 : p0_4551.accept 0 ⟨⟨40960000000,51200000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4566 : p0_4566.accept 0 ⟨⟨40960000000,51200000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4551_4583 : f0_4551_4583.accept 0 ⟨⟨40960000000,51200000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4551 done_p0_4566 (by decide +kernel)
theorem done_p0_4588 : p0_4588.accept 0 ⟨⟨51200000000,61440000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4604 : p0_4604.accept 0 ⟨⟨51200000000,56320000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4619 : p0_4619.accept 0 ⟨⟨56320000000,61440000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4604_4628 : f0_4604_4628.accept 0 ⟨⟨51200000000,61440000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4604 done_p0_4619 (by decide +kernel)
theorem done_f0_4588_4628 : f0_4588_4628.accept 0 ⟨⟨51200000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4588 done_f0_4604_4628 (by decide +kernel)
theorem done_f0_4551_4628 : f0_4551_4628.accept 0 ⟨⟨40960000000,61440000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4551_4583 done_f0_4588_4628 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
