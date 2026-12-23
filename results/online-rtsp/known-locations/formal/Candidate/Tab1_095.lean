import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_11436 : p1_11436.accept 1 ⟨⟨122880000000,128000000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11458 : p1_11458.accept 1 ⟨⟨122880000000,128000000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11436_11462 : f1_11436_11462.accept 1 ⟨⟨122880000000,128000000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11436 done_p1_11458 (by decide +kernel)
theorem done_p1_11467 : p1_11467.accept 1 ⟨⟨128000000000,133120000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11436_11489 : f1_11436_11489.accept 1 ⟨⟨122880000000,133120000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11436_11462 done_p1_11467 (by decide +kernel)
theorem done_p1_11493 : p1_11493.accept 1 ⟨⟨122880000000,133120000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11436_11508 : f1_11436_11508.accept 1 ⟨⟨122880000000,133120000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11436_11489 done_p1_11493 (by decide +kernel)
theorem done_p1_11516 : p1_11516.accept 1 ⟨⟨133120000000,138240000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11538 : p1_11538.accept 1 ⟨⟨133120000000,138240000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11516_11547 : f1_11516_11547.accept 1 ⟨⟨133120000000,138240000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11516 done_p1_11538 (by decide +kernel)
theorem done_p1_11551 : p1_11551.accept 1 ⟨⟨138240000000,143360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11516_11556 : f1_11516_11556.accept 1 ⟨⟨133120000000,143360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11516_11547 done_p1_11551 (by decide +kernel)
theorem done_p1_11561 : p1_11561.accept 1 ⟨⟨133120000000,143360000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11516_11575 : f1_11516_11575.accept 1 ⟨⟨133120000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11516_11556 done_p1_11561 (by decide +kernel)
theorem done_f1_11436_11575 : f1_11436_11575.accept 1 ⟨⟨122880000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11436_11508 done_f1_11516_11575 (by decide +kernel)
theorem done_p1_11580 : p1_11580.accept 1 ⟨⟨143360000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11436_11596 : f1_11436_11596.accept 1 ⟨⟨122880000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11436_11575 done_p1_11580 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
