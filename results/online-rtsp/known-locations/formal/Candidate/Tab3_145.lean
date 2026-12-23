import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_18417 : p3_18417.accept 3 ⟨⟨122880000000,128000000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18435 : p3_18435.accept 3 ⟨⟨128000000000,133120000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18452 : p3_18452.accept 3 ⟨⟨128000000000,133120000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18435_18471 : f3_18435_18471.accept 3 ⟨⟨128000000000,133120000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18435 done_p3_18452 (by decide +kernel)
theorem done_f3_18417_18471 : f3_18417_18471.accept 3 ⟨⟨122880000000,133120000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18417 done_f3_18435_18471 (by decide +kernel)
theorem done_p3_18476 : p3_18476.accept 3 ⟨⟨122880000000,128000000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18494 : p3_18494.accept 3 ⟨⟨128000000000,130560000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18502 : p3_18502.accept 3 ⟨⟨130560000000,133120000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18494_18521 : f3_18494_18521.accept 3 ⟨⟨128000000000,133120000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18494 done_p3_18502 (by decide +kernel)
theorem done_p3_18525 : p3_18525.accept 3 ⟨⟨128000000000,130560000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18533 : p3_18533.accept 3 ⟨⟨130560000000,133120000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18525_18552 : f3_18525_18552.accept 3 ⟨⟨128000000000,133120000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18525 done_p3_18533 (by decide +kernel)
theorem done_f3_18494_18552 : f3_18494_18552.accept 3 ⟨⟨128000000000,133120000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18494_18521 done_f3_18525_18552 (by decide +kernel)
theorem done_f3_18476_18552 : f3_18476_18552.accept 3 ⟨⟨122880000000,133120000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18476 done_f3_18494_18552 (by decide +kernel)
theorem done_f3_18417_18552 : f3_18417_18552.accept 3 ⟨⟨122880000000,133120000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18417_18471 done_f3_18476_18552 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
