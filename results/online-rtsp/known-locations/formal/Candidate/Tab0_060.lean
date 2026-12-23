import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_7228 : p0_7228.accept 0 ⟨⟨40960000000,51200000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7244 : p0_7244.accept 0 ⟨⟨40960000000,51200000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7228_7258 : f0_7228_7258.accept 0 ⟨⟨40960000000,51200000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7228 done_p0_7244 (by decide +kernel)
theorem done_p0_7263 : p0_7263.accept 0 ⟨⟨51200000000,61440000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7278 : p0_7278.accept 0 ⟨⟨51200000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7263_7289 : f0_7263_7289.accept 0 ⟨⟨51200000000,61440000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7263 done_p0_7278 (by decide +kernel)
theorem done_f0_7228_7289 : f0_7228_7289.accept 0 ⟨⟨40960000000,61440000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7228_7258 done_f0_7263_7289 (by decide +kernel)
theorem done_p0_7296 : p0_7296.accept 0 ⟨⟨40960000000,51200000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7315 : p0_7315.accept 0 ⟨⟨40960000000,51200000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7296_7331 : f0_7296_7331.accept 0 ⟨⟨40960000000,51200000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7296 done_p0_7315 (by decide +kernel)
theorem done_p0_7336 : p0_7336.accept 0 ⟨⟨51200000000,61440000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7351 : p0_7351.accept 0 ⟨⟨51200000000,61440000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7336_7362 : f0_7336_7362.accept 0 ⟨⟨51200000000,61440000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7336 done_p0_7351 (by decide +kernel)
theorem done_f0_7296_7362 : f0_7296_7362.accept 0 ⟨⟨40960000000,61440000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7296_7331 done_f0_7336_7362 (by decide +kernel)
theorem done_f0_7228_7362 : f0_7228_7362.accept 0 ⟨⟨40960000000,61440000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7228_7289 done_f0_7296_7362 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
