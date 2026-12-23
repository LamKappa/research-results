import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_1422 : p0_1422.accept 0 ⟨⟨10240000000,15360000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1437 : p0_1437.accept 0 ⟨⟨10240000000,15360000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1422_1448 : f0_1422_1448.accept 0 ⟨⟨10240000000,15360000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1422 done_p0_1437 (by decide +kernel)
theorem done_p0_1453 : p0_1453.accept 0 ⟨⟨15360000000,20480000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1422_1465 : f0_1422_1465.accept 0 ⟨⟨10240000000,20480000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1422_1448 done_p0_1453 (by decide +kernel)
theorem done_p0_1471 : p0_1471.accept 0 ⟨⟨10240000000,15360000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1486 : p0_1486.accept 0 ⟨⟨10240000000,15360000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1471_1497 : f0_1471_1497.accept 0 ⟨⟨10240000000,15360000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1471 done_p0_1486 (by decide +kernel)
theorem done_p0_1501 : p0_1501.accept 0 ⟨⟨15360000000,20480000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1471_1510 : f0_1471_1510.accept 0 ⟨⟨10240000000,20480000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1471_1497 done_p0_1501 (by decide +kernel)
theorem done_f0_1422_1510 : f0_1422_1510.accept 0 ⟨⟨10240000000,20480000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1422_1465 done_f0_1471_1510 (by decide +kernel)
theorem done_p0_1517 : p0_1517.accept 0 ⟨⟨10240000000,15360000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1532 : p0_1532.accept 0 ⟨⟨10240000000,15360000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1517_1543 : f0_1517_1543.accept 0 ⟨⟨10240000000,15360000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1517 done_p0_1532 (by decide +kernel)
theorem done_p0_1547 : p0_1547.accept 0 ⟨⟨15360000000,20480000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1517_1556 : f0_1517_1556.accept 0 ⟨⟨10240000000,20480000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1517_1543 done_p0_1547 (by decide +kernel)
theorem done_p0_1562 : p0_1562.accept 0 ⟨⟨10240000000,15360000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1577 : p0_1577.accept 0 ⟨⟨10240000000,15360000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1562_1588 : f0_1562_1588.accept 0 ⟨⟨10240000000,15360000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1562 done_p0_1577 (by decide +kernel)
theorem done_p0_1592 : p0_1592.accept 0 ⟨⟨15360000000,20480000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1562_1599 : f0_1562_1599.accept 0 ⟨⟨10240000000,20480000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_1562_1588 done_p0_1592 (by decide +kernel)
theorem done_f0_1517_1599 : f0_1517_1599.accept 0 ⟨⟨10240000000,20480000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1517_1556 done_f0_1562_1599 (by decide +kernel)
theorem done_f0_1422_1599 : f0_1422_1599.accept 0 ⟨⟨10240000000,20480000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1422_1510 done_f0_1517_1599 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
