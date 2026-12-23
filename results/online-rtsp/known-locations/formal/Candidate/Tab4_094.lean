import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_12204 : p4_12204.accept 4 ⟨⟨122880000000,143360000000⟩,⟨0,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12229 : p4_12229.accept 4 ⟨⟨143360000000,153600000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12232 : p4_12232.accept 4 ⟨⟨153600000000,163840000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12241 : p4_12241.accept 4 ⟨⟨153600000000,163840000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12232_12258 : f4_12232_12258.accept 4 ⟨⟨153600000000,163840000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12232 done_p4_12241 (by decide +kernel)
theorem done_f4_12229_12258 : f4_12229_12258.accept 4 ⟨⟨143360000000,163840000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12229 done_f4_12232_12258 (by decide +kernel)
theorem done_p4_12261 : p4_12261.accept 4 ⟨⟨143360000000,163840000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12229_12277 : f4_12229_12277.accept 4 ⟨⟨143360000000,163840000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12229_12258 done_p4_12261 (by decide +kernel)
theorem done_f4_12204_12277 : f4_12204_12277.accept 4 ⟨⟨122880000000,163840000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12204 done_f4_12229_12277 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
