import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_6563 : p3_6563.accept 3 ⟨⟨40960000000,51200000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6579 : p3_6579.accept 3 ⟨⟨40960000000,46080000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6594 : p3_6594.accept 3 ⟨⟨46080000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6579_6603 : f3_6579_6603.accept 3 ⟨⟨40960000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6579 done_p3_6594 (by decide +kernel)
theorem done_f3_6563_6603 : f3_6563_6603.accept 3 ⟨⟨40960000000,51200000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6563 done_f3_6579_6603 (by decide +kernel)
theorem done_p3_6608 : p3_6608.accept 3 ⟨⟨51200000000,61440000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6623 : p3_6623.accept 3 ⟨⟨51200000000,61440000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6608_6642 : f3_6608_6642.accept 3 ⟨⟨51200000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6608 done_p3_6623 (by decide +kernel)
theorem done_f3_6563_6642 : f3_6563_6642.accept 3 ⟨⟨40960000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6563_6603 done_f3_6608_6642 (by decide +kernel)
theorem done_p3_6648 : p3_6648.accept 3 ⟨⟨61440000000,71680000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6663 : p3_6663.accept 3 ⟨⟨61440000000,71680000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6648_6674 : f3_6648_6674.accept 3 ⟨⟨61440000000,71680000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6648 done_p3_6663 (by decide +kernel)
theorem done_p3_6678 : p3_6678.accept 3 ⟨⟨71680000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6648_6697 : f3_6648_6697.accept 3 ⟨⟨61440000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6648_6674 done_p3_6678 (by decide +kernel)
theorem done_f3_6563_6697 : f3_6563_6697.accept 3 ⟨⟨40960000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6563_6642 done_f3_6648_6697 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
