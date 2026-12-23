import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_7195 : p5_7195.accept 5 ⟨⟨30720000000,33280000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7210 : p5_7210.accept 5 ⟨⟨30720000000,33280000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7195_7221 : f5_7195_7221.accept 5 ⟨⟨30720000000,33280000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7195 done_p5_7210 (by decide +kernel)
theorem done_p5_7226 : p5_7226.accept 5 ⟨⟨33280000000,35840000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7241 : p5_7241.accept 5 ⟨⟨33280000000,35840000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7226_7252 : f5_7226_7252.accept 5 ⟨⟨33280000000,35840000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7226 done_p5_7241 (by decide +kernel)
theorem done_f5_7195_7252 : f5_7195_7252.accept 5 ⟨⟨30720000000,35840000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7195_7221 done_f5_7226_7252 (by decide +kernel)
theorem done_p5_7258 : p5_7258.accept 5 ⟨⟨30720000000,33280000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7273 : p5_7273.accept 5 ⟨⟨30720000000,33280000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7258_7284 : f5_7258_7284.accept 5 ⟨⟨30720000000,33280000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7258 done_p5_7273 (by decide +kernel)
theorem done_p5_7289 : p5_7289.accept 5 ⟨⟨33280000000,35840000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7304 : p5_7304.accept 5 ⟨⟨33280000000,35840000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7289_7315 : f5_7289_7315.accept 5 ⟨⟨33280000000,35840000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7289 done_p5_7304 (by decide +kernel)
theorem done_f5_7258_7315 : f5_7258_7315.accept 5 ⟨⟨30720000000,35840000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7258_7284 done_f5_7289_7315 (by decide +kernel)
theorem done_f5_7195_7315 : f5_7195_7315.accept 5 ⟨⟨30720000000,35840000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7195_7252 done_f5_7258_7315 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
