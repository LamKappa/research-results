import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_1398 : p5_1398.accept 5 ⟨⟨15360000000,17920000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1421 : p5_1421.accept 5 ⟨⟨15360000000,16640000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1436 : p5_1436.accept 5 ⟨⟨16640000000,17920000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1421_1450 : f5_1421_1450.accept 5 ⟨⟨15360000000,17920000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_1421 done_p5_1436 (by decide +kernel)
theorem done_f5_1398_1450 : f5_1398_1450.accept 5 ⟨⟨15360000000,17920000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1398 done_f5_1421_1450 (by decide +kernel)
theorem done_p5_1455 : p5_1455.accept 5 ⟨⟨17920000000,20480000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1473 : p5_1473.accept 5 ⟨⟨17920000000,19200000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1490 : p5_1490.accept 5 ⟨⟨19200000000,20480000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1473_1499 : f5_1473_1499.accept 5 ⟨⟨17920000000,20480000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_1473 done_p5_1490 (by decide +kernel)
theorem done_f5_1455_1499 : f5_1455_1499.accept 5 ⟨⟨17920000000,20480000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1455 done_f5_1473_1499 (by decide +kernel)
theorem done_f5_1398_1499 : f5_1398_1499.accept 5 ⟨⟨15360000000,20480000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1398_1450 done_f5_1455_1499 (by decide +kernel)
theorem done_p5_1505 : p5_1505.accept 5 ⟨⟨15360000000,17920000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1520 : p5_1520.accept 5 ⟨⟨15360000000,17920000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1505_1531 : f5_1505_1531.accept 5 ⟨⟨15360000000,17920000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1505 done_p5_1520 (by decide +kernel)
theorem done_p5_1536 : p5_1536.accept 5 ⟨⟨17920000000,20480000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1551 : p5_1551.accept 5 ⟨⟨17920000000,20480000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1536_1562 : f5_1536_1562.accept 5 ⟨⟨17920000000,20480000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1536 done_p5_1551 (by decide +kernel)
theorem done_f5_1505_1562 : f5_1505_1562.accept 5 ⟨⟨15360000000,20480000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1505_1531 done_f5_1536_1562 (by decide +kernel)
theorem done_f5_1398_1562 : f5_1398_1562.accept 5 ⟨⟨15360000000,20480000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_1398_1499 done_f5_1505_1562 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
