import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_1729 : p1_1729.accept 1 ⟨⟨10240000000,15360000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1744 : p1_1744.accept 1 ⟨⟨10240000000,15360000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1729_1755 : f1_1729_1755.accept 1 ⟨⟨10240000000,15360000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1729 done_p1_1744 (by decide +kernel)
theorem done_p1_1760 : p1_1760.accept 1 ⟨⟨15360000000,20480000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1729_1776 : f1_1729_1776.accept 1 ⟨⟨10240000000,20480000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1729_1755 done_p1_1760 (by decide +kernel)
theorem done_p1_1782 : p1_1782.accept 1 ⟨⟨10240000000,15360000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1797 : p1_1797.accept 1 ⟨⟨10240000000,15360000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1782_1808 : f1_1782_1808.accept 1 ⟨⟨10240000000,15360000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1782 done_p1_1797 (by decide +kernel)
theorem done_p1_1812 : p1_1812.accept 1 ⟨⟨15360000000,20480000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1782_1825 : f1_1782_1825.accept 1 ⟨⟨10240000000,20480000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1782_1808 done_p1_1812 (by decide +kernel)
theorem done_f1_1729_1825 : f1_1729_1825.accept 1 ⟨⟨10240000000,20480000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1729_1776 done_f1_1782_1825 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
