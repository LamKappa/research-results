import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_1590 : p4_1590.accept 4 ⟨⟨40960000000,46080000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1605 : p4_1605.accept 4 ⟨⟨46080000000,51200000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1590_1614 : f4_1590_1614.accept 4 ⟨⟨40960000000,51200000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1590 done_p4_1605 (by decide +kernel)
theorem done_p4_1620 : p4_1620.accept 4 ⟨⟨40960000000,46080000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1642 : p4_1642.accept 4 ⟨⟨46080000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1620_1657 : f4_1620_1657.accept 4 ⟨⟨40960000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1620 done_p4_1642 (by decide +kernel)
theorem done_f4_1590_1657 : f4_1590_1657.accept 4 ⟨⟨40960000000,51200000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1590_1614 done_f4_1620_1657 (by decide +kernel)
theorem done_p4_1662 : p4_1662.accept 4 ⟨⟨51200000000,61440000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1684 : p4_1684.accept 4 ⟨⟨51200000000,56320000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1699 : p4_1699.accept 4 ⟨⟨56320000000,61440000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1684_1708 : f4_1684_1708.accept 4 ⟨⟨51200000000,61440000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1684 done_p4_1699 (by decide +kernel)
theorem done_f4_1662_1708 : f4_1662_1708.accept 4 ⟨⟨51200000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1662 done_f4_1684_1708 (by decide +kernel)
theorem done_f4_1590_1708 : f4_1590_1708.accept 4 ⟨⟨40960000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_1590_1657 done_f4_1662_1708 (by decide +kernel)
theorem done_p4_1714 : p4_1714.accept 4 ⟨⟨61440000000,71680000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1730 : p4_1730.accept 4 ⟨⟨61440000000,71680000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1714_1748 : f4_1714_1748.accept 4 ⟨⟨61440000000,71680000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1714 done_p4_1730 (by decide +kernel)
theorem done_p4_1751 : p4_1751.accept 4 ⟨⟨71680000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1714_1759 : f4_1714_1759.accept 4 ⟨⟨61440000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_1714_1748 done_p4_1751 (by decide +kernel)
theorem done_f4_1590_1759 : f4_1590_1759.accept 4 ⟨⟨40960000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_1590_1708 done_f4_1714_1759 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
