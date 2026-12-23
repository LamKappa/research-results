import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_6148 : p0_6148.accept 0 ⟨⟨40960000000,46080000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6163 : p0_6163.accept 0 ⟨⟨40960000000,46080000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6148_6174 : f0_6148_6174.accept 0 ⟨⟨40960000000,46080000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6148 done_p0_6163 (by decide +kernel)
theorem done_p0_6179 : p0_6179.accept 0 ⟨⟨46080000000,51200000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6196 : p0_6196.accept 0 ⟨⟨46080000000,51200000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6179_6207 : f0_6179_6207.accept 0 ⟨⟨46080000000,51200000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6179 done_p0_6196 (by decide +kernel)
theorem done_f0_6148_6207 : f0_6148_6207.accept 0 ⟨⟨40960000000,51200000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6148_6174 done_f0_6179_6207 (by decide +kernel)
theorem done_p0_6213 : p0_6213.accept 0 ⟨⟨40960000000,46080000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6236 : p0_6236.accept 0 ⟨⟨46080000000,51200000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6213_6254 : f0_6213_6254.accept 0 ⟨⟨40960000000,51200000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6213 done_p0_6236 (by decide +kernel)
theorem done_f0_6148_6254 : f0_6148_6254.accept 0 ⟨⟨40960000000,51200000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6148_6207 done_f0_6213_6254 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
