import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_22190 : p4_22190.accept 4 ⟨⟨133120000000,135680000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22215 : p4_22215.accept 4 ⟨⟨135680000000,138240000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22190_22235 : f4_22190_22235.accept 4 ⟨⟨133120000000,138240000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_22190 done_p4_22215 (by decide +kernel)
theorem done_p4_22239 : p4_22239.accept 4 ⟨⟨133120000000,138240000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22190_22254 : f4_22190_22254.accept 4 ⟨⟨133120000000,138240000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22190_22235 done_p4_22239 (by decide +kernel)
theorem done_p4_22260 : p4_22260.accept 4 ⟨⟨138240000000,143360000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22276 : p4_22276.accept 4 ⟨⟨138240000000,143360000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22260_22285 : f4_22260_22285.accept 4 ⟨⟨138240000000,143360000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22260 done_p4_22276 (by decide +kernel)
theorem done_f4_22190_22285 : f4_22190_22285.accept 4 ⟨⟨133120000000,143360000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22190_22254 done_f4_22260_22285 (by decide +kernel)
theorem done_p4_22291 : p4_22291.accept 4 ⟨⟨133120000000,138240000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22306 : p4_22306.accept 4 ⟨⟨133120000000,138240000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22291_22317 : f4_22291_22317.accept 4 ⟨⟨133120000000,138240000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22291 done_p4_22306 (by decide +kernel)
theorem done_p4_22322 : p4_22322.accept 4 ⟨⟨138240000000,143360000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22335 : p4_22335.accept 4 ⟨⟨138240000000,143360000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22322_22346 : f4_22322_22346.accept 4 ⟨⟨138240000000,143360000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22322 done_p4_22335 (by decide +kernel)
theorem done_f4_22291_22346 : f4_22291_22346.accept 4 ⟨⟨133120000000,143360000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22291_22317 done_f4_22322_22346 (by decide +kernel)
theorem done_f4_22190_22346 : f4_22190_22346.accept 4 ⟨⟨133120000000,143360000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22190_22285 done_f4_22291_22346 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
