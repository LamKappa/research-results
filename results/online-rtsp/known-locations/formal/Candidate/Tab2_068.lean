import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_7875 : p2_7875.accept 2 ⟨⟨112640000000,117760000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7890 : p2_7890.accept 2 ⟨⟨112640000000,117760000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7875_7901 : f2_7875_7901.accept 2 ⟨⟨112640000000,117760000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7875 done_p2_7890 (by decide +kernel)
theorem done_p2_7906 : p2_7906.accept 2 ⟨⟨117760000000,122880000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7921 : p2_7921.accept 2 ⟨⟨117760000000,122880000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7906_7932 : f2_7906_7932.accept 2 ⟨⟨117760000000,122880000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7906 done_p2_7921 (by decide +kernel)
theorem done_f2_7875_7932 : f2_7875_7932.accept 2 ⟨⟨112640000000,122880000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7875_7901 done_f2_7906_7932 (by decide +kernel)
theorem done_p2_7938 : p2_7938.accept 2 ⟨⟨112640000000,117760000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7954 : p2_7954.accept 2 ⟨⟨112640000000,117760000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7938_7976 : f2_7938_7976.accept 2 ⟨⟨112640000000,117760000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7938 done_p2_7954 (by decide +kernel)
theorem done_p2_7981 : p2_7981.accept 2 ⟨⟨117760000000,122880000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7938_8003 : f2_7938_8003.accept 2 ⟨⟨112640000000,122880000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7938_7976 done_p2_7981 (by decide +kernel)
theorem done_f2_7875_8003 : f2_7875_8003.accept 2 ⟨⟨112640000000,122880000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_7875_7932 done_f2_7938_8003 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
