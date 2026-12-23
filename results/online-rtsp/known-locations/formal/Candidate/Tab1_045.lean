import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_5275 : p1_5275.accept 1 ⟨⟨20480000000,25600000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5296 : p1_5296.accept 1 ⟨⟨25600000000,30720000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5275_5316 : f1_5275_5316.accept 1 ⟨⟨20480000000,30720000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_5275 done_p1_5296 (by decide +kernel)
theorem done_p1_5321 : p1_5321.accept 1 ⟨⟨20480000000,25600000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5342 : p1_5342.accept 1 ⟨⟨25600000000,30720000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5321_5363 : f1_5321_5363.accept 1 ⟨⟨20480000000,30720000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_5321 done_p1_5342 (by decide +kernel)
theorem done_f1_5275_5363 : f1_5275_5363.accept 1 ⟨⟨20480000000,30720000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5275_5316 done_f1_5321_5363 (by decide +kernel)
theorem done_p1_5369 : p1_5369.accept 1 ⟨⟨30720000000,35840000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5384 : p1_5384.accept 1 ⟨⟨35840000000,40960000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5369_5401 : f1_5369_5401.accept 1 ⟨⟨30720000000,40960000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_5369 done_p1_5384 (by decide +kernel)
theorem done_p1_5406 : p1_5406.accept 1 ⟨⟨30720000000,35840000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5419 : p1_5419.accept 1 ⟨⟨35840000000,40960000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5406_5438 : f1_5406_5438.accept 1 ⟨⟨30720000000,40960000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_5406 done_p1_5419 (by decide +kernel)
theorem done_f1_5369_5438 : f1_5369_5438.accept 1 ⟨⟨30720000000,40960000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5369_5401 done_f1_5406_5438 (by decide +kernel)
theorem done_f1_5275_5438 : f1_5275_5438.accept 1 ⟨⟨20480000000,40960000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5275_5363 done_f1_5369_5438 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
