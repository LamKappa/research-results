import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_3335 : p1_3335.accept 1 ⟨⟨33280000000,34560000000⟩,⟨35840000000,37120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3353 : p1_3353.accept 1 ⟨⟨33280000000,33920000000⟩,⟨37120000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3364 : p1_3364.accept 1 ⟨⟨33920000000,34560000000⟩,⟨37120000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3353_3381 : f1_3353_3381.accept 1 ⟨⟨33280000000,34560000000⟩,⟨37120000000,38400000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3353 done_p1_3364 (by decide +kernel)
theorem done_f1_3335_3381 : f1_3335_3381.accept 1 ⟨⟨33280000000,34560000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3335 done_f1_3353_3381 (by decide +kernel)
theorem done_p1_3385 : p1_3385.accept 1 ⟨⟨34560000000,35840000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3335_3408 : f1_3335_3408.accept 1 ⟨⟨33280000000,35840000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_3335_3381 done_p1_3385 (by decide +kernel)
theorem done_p1_3412 : p1_3412.accept 1 ⟨⟨33280000000,34560000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3423 : p1_3423.accept 1 ⟨⟨34560000000,35200000000⟩,⟨38400000000,39680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3441 : p1_3441.accept 1 ⟨⟨35200000000,35840000000⟩,⟨38400000000,39040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3454 : p1_3454.accept 1 ⟨⟨35200000000,35840000000⟩,⟨39040000000,39680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3441_3466 : f1_3441_3466.accept 1 ⟨⟨35200000000,35840000000⟩,⟨38400000000,39680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3441 done_p1_3454 (by decide +kernel)
theorem done_f1_3423_3466 : f1_3423_3466.accept 1 ⟨⟨34560000000,35840000000⟩,⟨38400000000,39680000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3423 done_f1_3441_3466 (by decide +kernel)
theorem done_p1_3468 : p1_3468.accept 1 ⟨⟨34560000000,35840000000⟩,⟨39680000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3423_3469 : f1_3423_3469.accept 1 ⟨⟨34560000000,35840000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3423_3466 done_p1_3468 (by decide +kernel)
theorem done_f1_3412_3469 : f1_3412_3469.accept 1 ⟨⟨33280000000,35840000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3412 done_f1_3423_3469 (by decide +kernel)
theorem done_f1_3335_3469 : f1_3335_3469.accept 1 ⟨⟨33280000000,35840000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3335_3408 done_f1_3412_3469 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
