import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_1813 : p2_1813.accept 2 ⟨⟨61440000000,66560000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1834 : p2_1834.accept 2 ⟨⟨61440000000,66560000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1813_1855 : f2_1813_1855.accept 2 ⟨⟨61440000000,66560000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1813 done_p2_1834 (by decide +kernel)
theorem done_p2_1861 : p2_1861.accept 2 ⟨⟨66560000000,69120000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1876 : p2_1876.accept 2 ⟨⟨69120000000,71680000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1861_1887 : f2_1861_1887.accept 2 ⟨⟨66560000000,71680000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1861 done_p2_1876 (by decide +kernel)
theorem done_p2_1892 : p2_1892.accept 2 ⟨⟨66560000000,71680000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1861_1912 : f2_1861_1912.accept 2 ⟨⟨66560000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1861_1887 done_p2_1892 (by decide +kernel)
theorem done_f2_1813_1912 : f2_1813_1912.accept 2 ⟨⟨61440000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1813_1855 done_f2_1861_1912 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
