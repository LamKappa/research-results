import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_19977 : p4_19977.accept 4 ⟨⟨92160000000,94720000000⟩,⟨235520000000,238080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19992 : p4_19992.accept 4 ⟨⟨92160000000,94720000000⟩,⟨238080000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19977_20003 : f4_19977_20003.accept 4 ⟨⟨92160000000,94720000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19977 done_p4_19992 (by decide +kernel)
theorem done_p4_20008 : p4_20008.accept 4 ⟨⟨94720000000,97280000000⟩,⟨235520000000,238080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20023 : p4_20023.accept 4 ⟨⟨94720000000,97280000000⟩,⟨238080000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20008_20034 : f4_20008_20034.accept 4 ⟨⟨94720000000,97280000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20008 done_p4_20023 (by decide +kernel)
theorem done_f4_19977_20034 : f4_19977_20034.accept 4 ⟨⟨92160000000,97280000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19977_20003 done_f4_20008_20034 (by decide +kernel)
theorem done_p4_20040 : p4_20040.accept 4 ⟨⟨92160000000,94720000000⟩,⟨240640000000,243200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20055 : p4_20055.accept 4 ⟨⟨92160000000,94720000000⟩,⟨243200000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20040_20064 : f4_20040_20064.accept 4 ⟨⟨92160000000,94720000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20040 done_p4_20055 (by decide +kernel)
theorem done_p4_20069 : p4_20069.accept 4 ⟨⟨94720000000,97280000000⟩,⟨240640000000,243200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20084 : p4_20084.accept 4 ⟨⟨94720000000,97280000000⟩,⟨243200000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20069_20095 : f4_20069_20095.accept 4 ⟨⟨94720000000,97280000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20069 done_p4_20084 (by decide +kernel)
theorem done_f4_20040_20095 : f4_20040_20095.accept 4 ⟨⟨92160000000,97280000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20040_20064 done_f4_20069_20095 (by decide +kernel)
theorem done_f4_19977_20095 : f4_19977_20095.accept 4 ⟨⟨92160000000,97280000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19977_20034 done_f4_20040_20095 (by decide +kernel)
theorem done_p4_20101 : p4_20101.accept 4 ⟨⟨97280000000,102400000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20122 : p4_20122.accept 4 ⟨⟨97280000000,102400000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20101_20142 : f4_20101_20142.accept 4 ⟨⟨97280000000,102400000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20101 done_p4_20122 (by decide +kernel)
theorem done_f4_19977_20142 : f4_19977_20142.accept 4 ⟨⟨92160000000,102400000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19977_20095 done_f4_20101_20142 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
