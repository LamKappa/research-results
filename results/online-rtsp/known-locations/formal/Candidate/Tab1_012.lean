import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_1472 : p1_1472.accept 1 ⟨⟨10240000000,15360000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1487 : p1_1487.accept 1 ⟨⟨10240000000,15360000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1472_1498 : f1_1472_1498.accept 1 ⟨⟨10240000000,15360000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1472 done_p1_1487 (by decide +kernel)
theorem done_p1_1503 : p1_1503.accept 1 ⟨⟨15360000000,20480000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1518 : p1_1518.accept 1 ⟨⟨15360000000,20480000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1503_1529 : f1_1503_1529.accept 1 ⟨⟨15360000000,20480000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1503 done_p1_1518 (by decide +kernel)
theorem done_f1_1472_1529 : f1_1472_1529.accept 1 ⟨⟨10240000000,20480000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1472_1498 done_f1_1503_1529 (by decide +kernel)
theorem done_p1_1535 : p1_1535.accept 1 ⟨⟨10240000000,15360000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1550 : p1_1550.accept 1 ⟨⟨10240000000,15360000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1535_1561 : f1_1535_1561.accept 1 ⟨⟨10240000000,15360000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1535 done_p1_1550 (by decide +kernel)
theorem done_p1_1566 : p1_1566.accept 1 ⟨⟨15360000000,20480000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1581 : p1_1581.accept 1 ⟨⟨15360000000,20480000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1566_1592 : f1_1566_1592.accept 1 ⟨⟨15360000000,20480000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1566 done_p1_1581 (by decide +kernel)
theorem done_f1_1535_1592 : f1_1535_1592.accept 1 ⟨⟨10240000000,20480000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1535_1561 done_f1_1566_1592 (by decide +kernel)
theorem done_f1_1472_1592 : f1_1472_1592.accept 1 ⟨⟨10240000000,20480000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1472_1529 done_f1_1535_1592 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
