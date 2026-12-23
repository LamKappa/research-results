import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8865 : p2_8865.accept 2 ⟨⟨102400000000,112640000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8892 : p2_8892.accept 2 ⟨⟨102400000000,112640000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8865_8903 : f2_8865_8903.accept 2 ⟨⟨102400000000,112640000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8865 done_p2_8892 (by decide +kernel)
theorem done_p2_8910 : p2_8910.accept 2 ⟨⟨112640000000,117760000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8928 : p2_8928.accept 2 ⟨⟨117760000000,122880000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8910_8935 : f2_8910_8935.accept 2 ⟨⟨112640000000,122880000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8910 done_p2_8928 (by decide +kernel)
theorem done_p2_8940 : p2_8940.accept 2 ⟨⟨112640000000,122880000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8910_8952 : f2_8910_8952.accept 2 ⟨⟨112640000000,122880000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8910_8935 done_p2_8940 (by decide +kernel)
theorem done_f2_8865_8952 : f2_8865_8952.accept 2 ⟨⟨102400000000,122880000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8865_8903 done_f2_8910_8952 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
