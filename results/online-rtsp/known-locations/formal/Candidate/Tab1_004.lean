import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_496 : p1_496.accept 1 ⟨⟨5120000000,10240000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_511 : p1_511.accept 1 ⟨⟨5120000000,10240000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_496_522 : f1_496_522.accept 1 ⟨⟨5120000000,10240000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_496 done_p1_511 (by decide +kernel)
theorem done_p1_527 : p1_527.accept 1 ⟨⟨5120000000,10240000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_542 : p1_542.accept 1 ⟨⟨5120000000,10240000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_527_553 : f1_527_553.accept 1 ⟨⟨5120000000,10240000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_527 done_p1_542 (by decide +kernel)
theorem done_f1_496_553 : f1_496_553.accept 1 ⟨⟨5120000000,10240000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_496_522 done_f1_527_553 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
