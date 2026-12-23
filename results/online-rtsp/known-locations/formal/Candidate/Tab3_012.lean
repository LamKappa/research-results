import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_1470 : p3_1470.accept 3 ⟨⟨10240000000,15360000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1485 : p3_1485.accept 3 ⟨⟨10240000000,15360000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1470_1496 : f3_1470_1496.accept 3 ⟨⟨10240000000,15360000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1470 done_p3_1485 (by decide +kernel)
theorem done_p3_1501 : p3_1501.accept 3 ⟨⟨15360000000,20480000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1516 : p3_1516.accept 3 ⟨⟨15360000000,20480000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1501_1527 : f3_1501_1527.accept 3 ⟨⟨15360000000,20480000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1501 done_p3_1516 (by decide +kernel)
theorem done_f3_1470_1527 : f3_1470_1527.accept 3 ⟨⟨10240000000,20480000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1470_1496 done_f3_1501_1527 (by decide +kernel)
theorem done_p3_1533 : p3_1533.accept 3 ⟨⟨10240000000,15360000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1548 : p3_1548.accept 3 ⟨⟨10240000000,15360000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1533_1559 : f3_1533_1559.accept 3 ⟨⟨10240000000,15360000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1533 done_p3_1548 (by decide +kernel)
theorem done_p3_1564 : p3_1564.accept 3 ⟨⟨15360000000,20480000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1579 : p3_1579.accept 3 ⟨⟨15360000000,20480000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1564_1590 : f3_1564_1590.accept 3 ⟨⟨15360000000,20480000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1564 done_p3_1579 (by decide +kernel)
theorem done_f3_1533_1590 : f3_1533_1590.accept 3 ⟨⟨10240000000,20480000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1533_1559 done_f3_1564_1590 (by decide +kernel)
theorem done_f3_1470_1590 : f3_1470_1590.accept 3 ⟨⟨10240000000,20480000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1470_1527 done_f3_1533_1590 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
