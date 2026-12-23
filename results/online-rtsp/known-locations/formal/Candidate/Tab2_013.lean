import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_1477 : p2_1477.accept 2 ⟨⟨40960000000,51200000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1486 : p2_1486.accept 2 ⟨⟨51200000000,56320000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1495 : p2_1495.accept 2 ⟨⟨56320000000,61440000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1512 : p2_1512.accept 2 ⟨⟨56320000000,61440000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1495_1523 : f2_1495_1523.accept 2 ⟨⟨56320000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1495 done_p2_1512 (by decide +kernel)
theorem done_f2_1486_1523 : f2_1486_1523.accept 2 ⟨⟨51200000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1486 done_f2_1495_1523 (by decide +kernel)
theorem done_p2_1527 : p2_1527.accept 2 ⟨⟨51200000000,56320000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1536 : p2_1536.accept 2 ⟨⟨56320000000,61440000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1551 : p2_1551.accept 2 ⟨⟨56320000000,61440000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1536_1560 : f2_1536_1560.accept 2 ⟨⟨56320000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1536 done_p2_1551 (by decide +kernel)
theorem done_f2_1527_1560 : f2_1527_1560.accept 2 ⟨⟨51200000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1527 done_f2_1536_1560 (by decide +kernel)
theorem done_f2_1486_1560 : f2_1486_1560.accept 2 ⟨⟨51200000000,61440000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1486_1523 done_f2_1527_1560 (by decide +kernel)
theorem done_f2_1477_1560 : f2_1477_1560.accept 2 ⟨⟨40960000000,61440000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1477 done_f2_1486_1560 (by decide +kernel)
theorem done_p2_1565 : p2_1565.accept 2 ⟨⟨40960000000,51200000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1575 : p2_1575.accept 2 ⟨⟨51200000000,56320000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1583 : p2_1583.accept 2 ⟨⟨56320000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1575_1606 : f2_1575_1606.accept 2 ⟨⟨51200000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1575 done_p2_1583 (by decide +kernel)
theorem done_p2_1610 : p2_1610.accept 2 ⟨⟨51200000000,56320000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1619 : p2_1619.accept 2 ⟨⟨56320000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1610_1637 : f2_1610_1637.accept 2 ⟨⟨51200000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1610 done_p2_1619 (by decide +kernel)
theorem done_f2_1575_1637 : f2_1575_1637.accept 2 ⟨⟨51200000000,61440000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1575_1606 done_f2_1610_1637 (by decide +kernel)
theorem done_f2_1565_1637 : f2_1565_1637.accept 2 ⟨⟨40960000000,61440000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1565 done_f2_1575_1637 (by decide +kernel)
theorem done_f2_1477_1637 : f2_1477_1637.accept 2 ⟨⟨40960000000,61440000000⟩,⟨81920000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1477_1560 done_f2_1565_1637 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
