import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_17504 : p4_17504.accept 4 ⟨⟨102400000000,104960000000⟩,⟨163840000000,166400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17517 : p4_17517.accept 4 ⟨⟨102400000000,104960000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17504_17528 : f4_17504_17528.accept 4 ⟨⟨102400000000,104960000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17504 done_p4_17517 (by decide +kernel)
theorem done_p4_17532 : p4_17532.accept 4 ⟨⟨104960000000,107520000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17504_17543 : f4_17504_17543.accept 4 ⟨⟨102400000000,107520000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17504_17528 done_p4_17532 (by decide +kernel)
theorem done_p4_17549 : p4_17549.accept 4 ⟨⟨102400000000,104960000000⟩,⟨168960000000,171520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17564 : p4_17564.accept 4 ⟨⟨102400000000,104960000000⟩,⟨171520000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17549_17575 : f4_17549_17575.accept 4 ⟨⟨102400000000,104960000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17549 done_p4_17564 (by decide +kernel)
theorem done_p4_17580 : p4_17580.accept 4 ⟨⟨104960000000,107520000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17549_17594 : f4_17549_17594.accept 4 ⟨⟨102400000000,107520000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17549_17575 done_p4_17580 (by decide +kernel)
theorem done_f4_17504_17594 : f4_17504_17594.accept 4 ⟨⟨102400000000,107520000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_17504_17543 done_f4_17549_17594 (by decide +kernel)
theorem done_p4_17599 : p4_17599.accept 4 ⟨⟨107520000000,112640000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17621 : p4_17621.accept 4 ⟨⟨107520000000,110080000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17635 : p4_17635.accept 4 ⟨⟨110080000000,112640000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17621_17645 : f4_17621_17645.accept 4 ⟨⟨107520000000,112640000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17621 done_p4_17635 (by decide +kernel)
theorem done_f4_17599_17645 : f4_17599_17645.accept 4 ⟨⟨107520000000,112640000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17599 done_f4_17621_17645 (by decide +kernel)
theorem done_f4_17504_17645 : f4_17504_17645.accept 4 ⟨⟨102400000000,112640000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17504_17594 done_f4_17599_17645 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
