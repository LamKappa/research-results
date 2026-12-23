import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_2952 : p2_2952.accept 2 ⟨⟨61440000000,66560000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2967 : p2_2967.accept 2 ⟨⟨61440000000,66560000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2952_2978 : f2_2952_2978.accept 2 ⟨⟨61440000000,66560000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2952 done_p2_2967 (by decide +kernel)
theorem done_p2_2983 : p2_2983.accept 2 ⟨⟨66560000000,71680000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2998 : p2_2998.accept 2 ⟨⟨66560000000,71680000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2983_3009 : f2_2983_3009.accept 2 ⟨⟨66560000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2983 done_p2_2998 (by decide +kernel)
theorem done_f2_2952_3009 : f2_2952_3009.accept 2 ⟨⟨61440000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2952_2978 done_f2_2983_3009 (by decide +kernel)
theorem done_p2_3014 : p2_3014.accept 2 ⟨⟨61440000000,66560000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3034 : p2_3034.accept 2 ⟨⟨66560000000,71680000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3049 : p2_3049.accept 2 ⟨⟨66560000000,71680000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3034_3060 : f2_3034_3060.accept 2 ⟨⟨66560000000,71680000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3034 done_p2_3049 (by decide +kernel)
theorem done_f2_3014_3060 : f2_3014_3060.accept 2 ⟨⟨61440000000,71680000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3014 done_f2_3034_3060 (by decide +kernel)
theorem done_f2_2952_3060 : f2_2952_3060.accept 2 ⟨⟨61440000000,71680000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2952_3009 done_f2_3014_3060 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
