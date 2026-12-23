import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_15166 : p5_15166.accept 5 ⟨⟨71680000000,74240000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15181 : p5_15181.accept 5 ⟨⟨71680000000,74240000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15166_15192 : f5_15166_15192.accept 5 ⟨⟨71680000000,74240000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15166 done_p5_15181 (by decide +kernel)
theorem done_p5_15197 : p5_15197.accept 5 ⟨⟨74240000000,76800000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15210 : p5_15210.accept 5 ⟨⟨74240000000,76800000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15197_15221 : f5_15197_15221.accept 5 ⟨⟨74240000000,76800000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15197 done_p5_15210 (by decide +kernel)
theorem done_f5_15166_15221 : f5_15166_15221.accept 5 ⟨⟨71680000000,76800000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15166_15192 done_f5_15197_15221 (by decide +kernel)
theorem done_p5_15227 : p5_15227.accept 5 ⟨⟨71680000000,74240000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15242 : p5_15242.accept 5 ⟨⟨71680000000,74240000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15227_15253 : f5_15227_15253.accept 5 ⟨⟨71680000000,74240000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15227 done_p5_15242 (by decide +kernel)
theorem done_p5_15258 : p5_15258.accept 5 ⟨⟨74240000000,76800000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15273 : p5_15273.accept 5 ⟨⟨74240000000,76800000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15258_15284 : f5_15258_15284.accept 5 ⟨⟨74240000000,76800000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15258 done_p5_15273 (by decide +kernel)
theorem done_f5_15227_15284 : f5_15227_15284.accept 5 ⟨⟨71680000000,76800000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15227_15253 done_f5_15258_15284 (by decide +kernel)
theorem done_f5_15166_15284 : f5_15166_15284.accept 5 ⟨⟨71680000000,76800000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_15166_15221 done_f5_15227_15284 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
