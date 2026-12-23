import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_20295 : p4_20295.accept 4 ⟨⟨102400000000,104960000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20316 : p4_20316.accept 4 ⟨⟨104960000000,107520000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20295_20327 : f4_20295_20327.accept 4 ⟨⟨102400000000,107520000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20295 done_p4_20316 (by decide +kernel)
theorem done_p4_20333 : p4_20333.accept 4 ⟨⟨102400000000,104960000000⟩,⟨220160000000,222720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20348 : p4_20348.accept 4 ⟨⟨102400000000,104960000000⟩,⟨222720000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20333_20361 : f4_20333_20361.accept 4 ⟨⟨102400000000,104960000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20333 done_p4_20348 (by decide +kernel)
theorem done_p4_20365 : p4_20365.accept 4 ⟨⟨104960000000,107520000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20333_20372 : f4_20333_20372.accept 4 ⟨⟨102400000000,107520000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20333_20361 done_p4_20365 (by decide +kernel)
theorem done_f4_20295_20372 : f4_20295_20372.accept 4 ⟨⟨102400000000,107520000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20295_20327 done_f4_20333_20372 (by decide +kernel)
theorem done_p4_20377 : p4_20377.accept 4 ⟨⟨107520000000,112640000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20392 : p4_20392.accept 4 ⟨⟨107520000000,112640000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20377_20403 : f4_20377_20403.accept 4 ⟨⟨107520000000,112640000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20377 done_p4_20392 (by decide +kernel)
theorem done_f4_20295_20403 : f4_20295_20403.accept 4 ⟨⟨102400000000,112640000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20295_20372 done_f4_20377_20403 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
