import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_21903 : p4_21903.accept 4 ⟨⟨143360000000,153600000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21927 : p4_21927.accept 4 ⟨⟨143360000000,148480000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21950 : p4_21950.accept 4 ⟨⟨148480000000,153600000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21927_21958 : f4_21927_21958.accept 4 ⟨⟨143360000000,153600000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_21927 done_p4_21950 (by decide +kernel)
theorem done_f4_21903_21958 : f4_21903_21958.accept 4 ⟨⟨143360000000,153600000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21903 done_f4_21927_21958 (by decide +kernel)
theorem done_p4_21964 : p4_21964.accept 4 ⟨⟨153600000000,163840000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21980 : p4_21980.accept 4 ⟨⟨153600000000,163840000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21964_21991 : f4_21964_21991.accept 4 ⟨⟨153600000000,163840000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21964 done_p4_21980 (by decide +kernel)
theorem done_f4_21903_21991 : f4_21903_21991.accept 4 ⟨⟨143360000000,163840000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21903_21958 done_f4_21964_21991 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
