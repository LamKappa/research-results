import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_1682 : p5_1682.accept 5 ⟨⟨15360000000,17920000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1697 : p5_1697.accept 5 ⟨⟨15360000000,17920000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1682_1708 : f5_1682_1708.accept 5 ⟨⟨15360000000,17920000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1682 done_p5_1697 (by decide +kernel)
theorem done_p5_1713 : p5_1713.accept 5 ⟨⟨17920000000,20480000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1728 : p5_1728.accept 5 ⟨⟨17920000000,20480000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1713_1739 : f5_1713_1739.accept 5 ⟨⟨17920000000,20480000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1713 done_p5_1728 (by decide +kernel)
theorem done_f5_1682_1739 : f5_1682_1739.accept 5 ⟨⟨15360000000,20480000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1682_1708 done_f5_1713_1739 (by decide +kernel)
theorem done_p5_1745 : p5_1745.accept 5 ⟨⟨15360000000,17920000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1760 : p5_1760.accept 5 ⟨⟨15360000000,17920000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1745_1771 : f5_1745_1771.accept 5 ⟨⟨15360000000,17920000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1745 done_p5_1760 (by decide +kernel)
theorem done_p5_1776 : p5_1776.accept 5 ⟨⟨17920000000,20480000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1791 : p5_1791.accept 5 ⟨⟨17920000000,20480000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1776_1802 : f5_1776_1802.accept 5 ⟨⟨17920000000,20480000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1776 done_p5_1791 (by decide +kernel)
theorem done_f5_1745_1802 : f5_1745_1802.accept 5 ⟨⟨15360000000,20480000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1745_1771 done_f5_1776_1802 (by decide +kernel)
theorem done_f5_1682_1802 : f5_1682_1802.accept 5 ⟨⟨15360000000,20480000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_1682_1739 done_f5_1745_1802 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
