import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_15232 : p4_15232.accept 4 ⟨⟨112640000000,117760000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15254 : p4_15254.accept 4 ⟨⟨117760000000,122880000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15232_15268 : f4_15232_15268.accept 4 ⟨⟨112640000000,122880000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15232 done_p4_15254 (by decide +kernel)
theorem done_p4_15273 : p4_15273.accept 4 ⟨⟨112640000000,117760000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15297 : p4_15297.accept 4 ⟨⟨117760000000,122880000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15273_15311 : f4_15273_15311.accept 4 ⟨⟨112640000000,122880000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15273 done_p4_15297 (by decide +kernel)
theorem done_f4_15232_15311 : f4_15232_15311.accept 4 ⟨⟨112640000000,122880000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_15232_15268 done_f4_15273_15311 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
