import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_24754 : p4_24754.accept 4 ⟨⟨102400000000,112640000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24770 : p4_24770.accept 4 ⟨⟨102400000000,112640000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24754_24781 : f4_24754_24781.accept 4 ⟨⟨102400000000,112640000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24754 done_p4_24770 (by decide +kernel)
theorem done_p4_24786 : p4_24786.accept 4 ⟨⟨112640000000,122880000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24813 : p4_24813.accept 4 ⟨⟨112640000000,122880000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24786_24826 : f4_24786_24826.accept 4 ⟨⟨112640000000,122880000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24786 done_p4_24813 (by decide +kernel)
theorem done_f4_24754_24826 : f4_24754_24826.accept 4 ⟨⟨102400000000,122880000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_24754_24781 done_f4_24786_24826 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
