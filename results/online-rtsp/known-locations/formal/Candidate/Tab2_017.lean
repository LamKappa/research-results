import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_2007 : p2_2007.accept 2 ⟨⟨71680000000,76800000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2034 : p2_2034.accept 2 ⟨⟨71680000000,74240000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2049 : p2_2049.accept 2 ⟨⟨74240000000,76800000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2034_2060 : f2_2034_2060.accept 2 ⟨⟨71680000000,76800000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2034 done_p2_2049 (by decide +kernel)
theorem done_f2_2007_2060 : f2_2007_2060.accept 2 ⟨⟨71680000000,76800000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2007 done_f2_2034_2060 (by decide +kernel)
theorem done_p2_2065 : p2_2065.accept 2 ⟨⟨76800000000,81920000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2087 : p2_2087.accept 2 ⟨⟨76800000000,81920000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2065_2107 : f2_2065_2107.accept 2 ⟨⟨76800000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2065 done_p2_2087 (by decide +kernel)
theorem done_f2_2007_2107 : f2_2007_2107.accept 2 ⟨⟨71680000000,81920000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2007_2060 done_f2_2065_2107 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
