import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_4433 : p1_4433.accept 1 ⟨⟨30720000000,35840000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4448 : p1_4448.accept 1 ⟨⟨30720000000,35840000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4433_4459 : f1_4433_4459.accept 1 ⟨⟨30720000000,35840000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4433 done_p1_4448 (by decide +kernel)
theorem done_p1_4464 : p1_4464.accept 1 ⟨⟨35840000000,40960000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4483 : p1_4483.accept 1 ⟨⟨35840000000,40960000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4464_4494 : f1_4464_4494.accept 1 ⟨⟨35840000000,40960000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4464 done_p1_4483 (by decide +kernel)
theorem done_f1_4433_4494 : f1_4433_4494.accept 1 ⟨⟨30720000000,40960000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4433_4459 done_f1_4464_4494 (by decide +kernel)
theorem done_p1_4500 : p1_4500.accept 1 ⟨⟨30720000000,35840000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4515 : p1_4515.accept 1 ⟨⟨30720000000,35840000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4500_4526 : f1_4500_4526.accept 1 ⟨⟨30720000000,35840000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4500 done_p1_4515 (by decide +kernel)
theorem done_p1_4531 : p1_4531.accept 1 ⟨⟨35840000000,40960000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4546 : p1_4546.accept 1 ⟨⟨35840000000,40960000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4531_4557 : f1_4531_4557.accept 1 ⟨⟨35840000000,40960000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4531 done_p1_4546 (by decide +kernel)
theorem done_f1_4500_4557 : f1_4500_4557.accept 1 ⟨⟨30720000000,40960000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4500_4526 done_f1_4531_4557 (by decide +kernel)
theorem done_f1_4433_4557 : f1_4433_4557.accept 1 ⟨⟨30720000000,40960000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4433_4494 done_f1_4500_4557 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
