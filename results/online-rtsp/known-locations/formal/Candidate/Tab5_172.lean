import Candidate.Sheet5_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_21849 : p5_21849.accept 5 ⟨⟨102400000000,107520000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21864 : p5_21864.accept 5 ⟨⟨102400000000,107520000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21849_21875 : f5_21849_21875.accept 5 ⟨⟨102400000000,107520000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21849 done_p5_21864 (by decide +kernel)
theorem done_p5_21880 : p5_21880.accept 5 ⟨⟨107520000000,112640000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21895 : p5_21895.accept 5 ⟨⟨107520000000,112640000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21880_21906 : f5_21880_21906.accept 5 ⟨⟨107520000000,112640000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21880 done_p5_21895 (by decide +kernel)
theorem done_f5_21849_21906 : f5_21849_21906.accept 5 ⟨⟨102400000000,112640000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21849_21875 done_f5_21880_21906 (by decide +kernel)
theorem done_p5_21912 : p5_21912.accept 5 ⟨⟨102400000000,107520000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21927 : p5_21927.accept 5 ⟨⟨102400000000,107520000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21912_21938 : f5_21912_21938.accept 5 ⟨⟨102400000000,107520000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21912 done_p5_21927 (by decide +kernel)
theorem done_p5_21943 : p5_21943.accept 5 ⟨⟨107520000000,112640000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21958 : p5_21958.accept 5 ⟨⟨107520000000,112640000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21943_21969 : f5_21943_21969.accept 5 ⟨⟨107520000000,112640000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21943 done_p5_21958 (by decide +kernel)
theorem done_f5_21912_21969 : f5_21912_21969.accept 5 ⟨⟨102400000000,112640000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21912_21938 done_f5_21943_21969 (by decide +kernel)
theorem done_f5_21849_21969 : f5_21849_21969.accept 5 ⟨⟨102400000000,112640000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_21849_21906 done_f5_21912_21969 (by decide +kernel)
theorem done_p5_21976 : p5_21976.accept 5 ⟨⟨112640000000,122880000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21997 : p5_21997.accept 5 ⟨⟨112640000000,122880000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21976_22016 : f5_21976_22016.accept 5 ⟨⟨112640000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21976 done_p5_21997 (by decide +kernel)
theorem done_f5_21849_22016 : f5_21849_22016.accept 5 ⟨⟨102400000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21849_21969 done_f5_21976_22016 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
