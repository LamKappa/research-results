import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_3454 : p3_3454.accept 3 ⟨⟨30720000000,33280000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3470 : p3_3470.accept 3 ⟨⟨33280000000,35840000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3484 : p3_3484.accept 3 ⟨⟨33280000000,35840000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3470_3494 : f3_3470_3494.accept 3 ⟨⟨33280000000,35840000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3470 done_p3_3484 (by decide +kernel)
theorem done_f3_3454_3494 : f3_3454_3494.accept 3 ⟨⟨30720000000,35840000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3454 done_f3_3470_3494 (by decide +kernel)
theorem done_p3_3499 : p3_3499.accept 3 ⟨⟨30720000000,33280000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3515 : p3_3515.accept 3 ⟨⟨33280000000,35840000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3499_3535 : f3_3499_3535.accept 3 ⟨⟨30720000000,35840000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3499 done_p3_3515 (by decide +kernel)
theorem done_f3_3454_3535 : f3_3454_3535.accept 3 ⟨⟨30720000000,35840000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3454_3494 done_f3_3499_3535 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
