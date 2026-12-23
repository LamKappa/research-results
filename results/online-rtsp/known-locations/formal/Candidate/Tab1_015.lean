import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_1832 : p1_1832.accept 1 ⟨⟨10240000000,15360000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1847 : p1_1847.accept 1 ⟨⟨10240000000,15360000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1832_1858 : f1_1832_1858.accept 1 ⟨⟨10240000000,15360000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1832 done_p1_1847 (by decide +kernel)
theorem done_p1_1862 : p1_1862.accept 1 ⟨⟨15360000000,20480000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1832_1873 : f1_1832_1873.accept 1 ⟨⟨10240000000,20480000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1832_1858 done_p1_1862 (by decide +kernel)
theorem done_p1_1879 : p1_1879.accept 1 ⟨⟨10240000000,15360000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1894 : p1_1894.accept 1 ⟨⟨10240000000,15360000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1879_1905 : f1_1879_1905.accept 1 ⟨⟨10240000000,15360000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1879 done_p1_1894 (by decide +kernel)
theorem done_p1_1909 : p1_1909.accept 1 ⟨⟨15360000000,20480000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1879_1924 : f1_1879_1924.accept 1 ⟨⟨10240000000,20480000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1879_1905 done_p1_1909 (by decide +kernel)
theorem done_f1_1832_1924 : f1_1832_1924.accept 1 ⟨⟨10240000000,20480000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1832_1873 done_f1_1879_1924 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
