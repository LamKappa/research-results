import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_12332 : p4_12332.accept 4 ⟨⟨143360000000,148480000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12336 : p4_12336.accept 4 ⟨⟨148480000000,153600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12363 : p4_12363.accept 4 ⟨⟨148480000000,151040000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12382 : p4_12382.accept 4 ⟨⟨151040000000,153600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12363_12388 : f4_12363_12388.accept 4 ⟨⟨148480000000,153600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12363 done_p4_12382 (by decide +kernel)
theorem done_f4_12336_12388 : f4_12336_12388.accept 4 ⟨⟨148480000000,153600000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12336 done_f4_12363_12388 (by decide +kernel)
theorem done_f4_12332_12388 : f4_12332_12388.accept 4 ⟨⟨143360000000,153600000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12332 done_f4_12336_12388 (by decide +kernel)
theorem done_p4_12392 : p4_12392.accept 4 ⟨⟨143360000000,148480000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12403 : p4_12403.accept 4 ⟨⟨148480000000,153600000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12406 : p4_12406.accept 4 ⟨⟨148480000000,151040000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12409 : p4_12409.accept 4 ⟨⟨151040000000,153600000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12406_12433 : f4_12406_12433.accept 4 ⟨⟨148480000000,153600000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12406 done_p4_12409 (by decide +kernel)
theorem done_f4_12403_12433 : f4_12403_12433.accept 4 ⟨⟨148480000000,153600000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12403 done_f4_12406_12433 (by decide +kernel)
theorem done_f4_12392_12433 : f4_12392_12433.accept 4 ⟨⟨143360000000,153600000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12392 done_f4_12403_12433 (by decide +kernel)
theorem done_f4_12332_12433 : f4_12332_12433.accept 4 ⟨⟨143360000000,153600000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12332_12388 done_f4_12392_12433 (by decide +kernel)
theorem done_p4_12438 : p4_12438.accept 4 ⟨⟨153600000000,158720000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12462 : p4_12462.accept 4 ⟨⟨153600000000,158720000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12438_12476 : f4_12438_12476.accept 4 ⟨⟨153600000000,158720000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12438 done_p4_12462 (by decide +kernel)
theorem done_p4_12478 : p4_12478.accept 4 ⟨⟨158720000000,163840000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12438_12479 : f4_12438_12479.accept 4 ⟨⟨153600000000,163840000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12438_12476 done_p4_12478 (by decide +kernel)
theorem done_p4_12482 : p4_12482.accept 4 ⟨⟨153600000000,163840000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12438_12486 : f4_12438_12486.accept 4 ⟨⟨153600000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12438_12479 done_p4_12482 (by decide +kernel)
theorem done_f4_12332_12486 : f4_12332_12486.accept 4 ⟨⟨143360000000,163840000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12332_12433 done_f4_12438_12486 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
