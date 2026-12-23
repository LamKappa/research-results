import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_1599 : p1_1599.accept 1 ⟨⟨10240000000,15360000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1614 : p1_1614.accept 1 ⟨⟨10240000000,15360000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1599_1625 : f1_1599_1625.accept 1 ⟨⟨10240000000,15360000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1599 done_p1_1614 (by decide +kernel)
theorem done_p1_1630 : p1_1630.accept 1 ⟨⟨15360000000,20480000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1645 : p1_1645.accept 1 ⟨⟨15360000000,20480000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1630_1656 : f1_1630_1656.accept 1 ⟨⟨15360000000,20480000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1630 done_p1_1645 (by decide +kernel)
theorem done_f1_1599_1656 : f1_1599_1656.accept 1 ⟨⟨10240000000,20480000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1599_1625 done_f1_1630_1656 (by decide +kernel)
theorem done_p1_1662 : p1_1662.accept 1 ⟨⟨10240000000,15360000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1677 : p1_1677.accept 1 ⟨⟨10240000000,15360000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1662_1688 : f1_1662_1688.accept 1 ⟨⟨10240000000,15360000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1662 done_p1_1677 (by decide +kernel)
theorem done_p1_1693 : p1_1693.accept 1 ⟨⟨15360000000,20480000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1708 : p1_1708.accept 1 ⟨⟨15360000000,20480000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1693_1719 : f1_1693_1719.accept 1 ⟨⟨15360000000,20480000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1693 done_p1_1708 (by decide +kernel)
theorem done_f1_1662_1719 : f1_1662_1719.accept 1 ⟨⟨10240000000,20480000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1662_1688 done_f1_1693_1719 (by decide +kernel)
theorem done_f1_1599_1719 : f1_1599_1719.accept 1 ⟨⟨10240000000,20480000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1599_1656 done_f1_1662_1719 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
