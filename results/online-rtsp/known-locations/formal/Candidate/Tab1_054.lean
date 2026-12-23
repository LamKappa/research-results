import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_6338 : p1_6338.accept 1 ⟨⟨40960000000,43520000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6348 : p1_6348.accept 1 ⟨⟨40960000000,41600000000⟩,⟨43520000000,44800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6374 : p1_6374.accept 1 ⟨⟨41600000000,42240000000⟩,⟨43520000000,44800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6348_6379 : f1_6348_6379.accept 1 ⟨⟨40960000000,42240000000⟩,⟨43520000000,44800000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6348 done_p1_6374 (by decide +kernel)
theorem done_p1_6381 : p1_6381.accept 1 ⟨⟨40960000000,42240000000⟩,⟨44800000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6348_6382 : f1_6348_6382.accept 1 ⟨⟨40960000000,42240000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6348_6379 done_p1_6381 (by decide +kernel)
theorem done_p1_6385 : p1_6385.accept 1 ⟨⟨42240000000,43520000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6348_6393 : f1_6348_6393.accept 1 ⟨⟨40960000000,43520000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6348_6382 done_p1_6385 (by decide +kernel)
theorem done_f1_6338_6393 : f1_6338_6393.accept 1 ⟨⟨40960000000,43520000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6338 done_f1_6348_6393 (by decide +kernel)
theorem done_p1_6396 : p1_6396.accept 1 ⟨⟨43520000000,46080000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6338_6404 : f1_6338_6404.accept 1 ⟨⟨40960000000,46080000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6338_6393 done_p1_6396 (by decide +kernel)
theorem done_p1_6410 : p1_6410.accept 1 ⟨⟨40960000000,43520000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6432 : p1_6432.accept 1 ⟨⟨43520000000,46080000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6452 : p1_6452.accept 1 ⟨⟨43520000000,46080000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6432_6463 : f1_6432_6463.accept 1 ⟨⟨43520000000,46080000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6432 done_p1_6452 (by decide +kernel)
theorem done_f1_6410_6463 : f1_6410_6463.accept 1 ⟨⟨40960000000,46080000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6410 done_f1_6432_6463 (by decide +kernel)
theorem done_f1_6338_6463 : f1_6338_6463.accept 1 ⟨⟨40960000000,46080000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6338_6404 done_f1_6410_6463 (by decide +kernel)
theorem done_p1_6467 : p1_6467.accept 1 ⟨⟨46080000000,51200000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6482 : p1_6482.accept 1 ⟨⟨46080000000,48640000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6506 : p1_6506.accept 1 ⟨⟨48640000000,51200000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6482_6514 : f1_6482_6514.accept 1 ⟨⟨46080000000,51200000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6482 done_p1_6506 (by decide +kernel)
theorem done_f1_6467_6514 : f1_6467_6514.accept 1 ⟨⟨46080000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6467 done_f1_6482_6514 (by decide +kernel)
theorem done_f1_6338_6514 : f1_6338_6514.accept 1 ⟨⟨40960000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6338_6463 done_f1_6467_6514 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
