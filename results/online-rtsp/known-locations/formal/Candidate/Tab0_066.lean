import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8008 : p0_8008.accept 0 ⟨⟨92160000000,102400000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8036 : p0_8036.accept 0 ⟨⟨92160000000,94720000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8045 : p0_8045.accept 0 ⟨⟨92160000000,93440000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8062 : p0_8062.accept 0 ⟨⟨93440000000,94720000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8045_8073 : f0_8045_8073.accept 0 ⟨⟨92160000000,94720000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_8045 done_p0_8062 (by decide +kernel)
theorem done_f0_8036_8073 : f0_8036_8073.accept 0 ⟨⟨92160000000,94720000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8036 done_f0_8045_8073 (by decide +kernel)
theorem done_p0_8076 : p0_8076.accept 0 ⟨⟨94720000000,97280000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8082 : p0_8082.accept 0 ⟨⟨94720000000,97280000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8076_8104 : f0_8076_8104.accept 0 ⟨⟨94720000000,97280000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8076 done_p0_8082 (by decide +kernel)
theorem done_f0_8036_8104 : f0_8036_8104.accept 0 ⟨⟨92160000000,97280000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8036_8073 done_f0_8076_8104 (by decide +kernel)
theorem done_p0_8109 : p0_8109.accept 0 ⟨⟨92160000000,97280000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8036_8125 : f0_8036_8125.accept 0 ⟨⟨92160000000,97280000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8036_8104 done_p0_8109 (by decide +kernel)
theorem done_p0_8130 : p0_8130.accept 0 ⟨⟨97280000000,99840000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8136 : p0_8136.accept 0 ⟨⟨97280000000,99840000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8130_8156 : f0_8130_8156.accept 0 ⟨⟨97280000000,99840000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8130 done_p0_8136 (by decide +kernel)
theorem done_p0_8159 : p0_8159.accept 0 ⟨⟨99840000000,102400000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8130_8175 : f0_8130_8175.accept 0 ⟨⟨97280000000,102400000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8130_8156 done_p0_8159 (by decide +kernel)
theorem done_p0_8179 : p0_8179.accept 0 ⟨⟨97280000000,102400000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8130_8188 : f0_8130_8188.accept 0 ⟨⟨97280000000,102400000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_8130_8175 done_p0_8179 (by decide +kernel)
theorem done_f0_8036_8188 : f0_8036_8188.accept 0 ⟨⟨92160000000,102400000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8036_8125 done_f0_8130_8188 (by decide +kernel)
theorem done_f0_8008_8188 : f0_8008_8188.accept 0 ⟨⟨92160000000,102400000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8008 done_f0_8036_8188 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
