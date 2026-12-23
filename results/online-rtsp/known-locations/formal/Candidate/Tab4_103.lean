import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_13395 : p4_13395.accept 4 ⟨⟨92160000000,97280000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13408 : p4_13408.accept 4 ⟨⟨92160000000,97280000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13395_13419 : f4_13395_13419.accept 4 ⟨⟨92160000000,97280000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_13395 done_p4_13408 (by decide +kernel)
theorem done_p4_13423 : p4_13423.accept 4 ⟨⟨97280000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13395_13436 : f4_13395_13436.accept 4 ⟨⟨92160000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_13395_13419 done_p4_13423 (by decide +kernel)
theorem done_p4_13442 : p4_13442.accept 4 ⟨⟨92160000000,97280000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13459 : p4_13459.accept 4 ⟨⟨92160000000,97280000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13442_13468 : f4_13442_13468.accept 4 ⟨⟨92160000000,97280000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_13442 done_p4_13459 (by decide +kernel)
theorem done_p4_13472 : p4_13472.accept 4 ⟨⟨97280000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13442_13491 : f4_13442_13491.accept 4 ⟨⟨92160000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_13442_13468 done_p4_13472 (by decide +kernel)
theorem done_f4_13395_13491 : f4_13395_13491.accept 4 ⟨⟨92160000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13395_13436 done_f4_13442_13491 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
