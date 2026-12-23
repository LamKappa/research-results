import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_18250 : p4_18250.accept 4 ⟨⟨102400000000,104960000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18272 : p4_18272.accept 4 ⟨⟨104960000000,107520000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18250_18279 : f4_18250_18279.accept 4 ⟨⟨102400000000,107520000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18250 done_p4_18272 (by decide +kernel)
theorem done_p4_18285 : p4_18285.accept 4 ⟨⟨102400000000,104960000000⟩,⟨199680000000,202240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18298 : p4_18298.accept 4 ⟨⟨102400000000,104960000000⟩,⟨202240000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18285_18309 : f4_18285_18309.accept 4 ⟨⟨102400000000,104960000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18285 done_p4_18298 (by decide +kernel)
theorem done_p4_18313 : p4_18313.accept 4 ⟨⟨104960000000,107520000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18285_18330 : f4_18285_18330.accept 4 ⟨⟨102400000000,107520000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18285_18309 done_p4_18313 (by decide +kernel)
theorem done_f4_18250_18330 : f4_18250_18330.accept 4 ⟨⟨102400000000,107520000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18250_18279 done_f4_18285_18330 (by decide +kernel)
theorem done_p4_18337 : p4_18337.accept 4 ⟨⟨107520000000,110080000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18359 : p4_18359.accept 4 ⟨⟨110080000000,112640000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18337_18380 : f4_18337_18380.accept 4 ⟨⟨107520000000,112640000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18337 done_p4_18359 (by decide +kernel)
theorem done_p4_18384 : p4_18384.accept 4 ⟨⟨107520000000,112640000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18337_18401 : f4_18337_18401.accept 4 ⟨⟨107520000000,112640000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18337_18380 done_p4_18384 (by decide +kernel)
theorem done_f4_18250_18401 : f4_18250_18401.accept 4 ⟨⟨102400000000,112640000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18250_18330 done_f4_18337_18401 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
