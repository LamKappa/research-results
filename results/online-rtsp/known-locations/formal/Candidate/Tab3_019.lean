import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_2349 : p3_2349.accept 3 ⟨⟨20480000000,25600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2364 : p3_2364.accept 3 ⟨⟨20480000000,25600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2349_2379 : f3_2349_2379.accept 3 ⟨⟨20480000000,25600000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2349 done_p3_2364 (by decide +kernel)
theorem done_p3_2384 : p3_2384.accept 3 ⟨⟨25600000000,30720000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2349_2406 : f3_2349_2406.accept 3 ⟨⟨20480000000,30720000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2349_2379 done_p3_2384 (by decide +kernel)
theorem done_p3_2413 : p3_2413.accept 3 ⟨⟨20480000000,23040000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2431 : p3_2431.accept 3 ⟨⟨23040000000,25600000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2413_2437 : f3_2413_2437.accept 3 ⟨⟨20480000000,25600000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2413 done_p3_2431 (by decide +kernel)
theorem done_p3_2442 : p3_2442.accept 3 ⟨⟨20480000000,23040000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2458 : p3_2458.accept 3 ⟨⟨23040000000,25600000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2442_2472 : f3_2442_2472.accept 3 ⟨⟨20480000000,25600000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2442 done_p3_2458 (by decide +kernel)
theorem done_f3_2413_2472 : f3_2413_2472.accept 3 ⟨⟨20480000000,25600000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2413_2437 done_f3_2442_2472 (by decide +kernel)
theorem done_p3_2477 : p3_2477.accept 3 ⟨⟨25600000000,30720000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2496 : p3_2496.accept 3 ⟨⟨25600000000,30720000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2477_2511 : f3_2477_2511.accept 3 ⟨⟨25600000000,30720000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2477 done_p3_2496 (by decide +kernel)
theorem done_f3_2413_2511 : f3_2413_2511.accept 3 ⟨⟨20480000000,30720000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2413_2472 done_f3_2477_2511 (by decide +kernel)
theorem done_f3_2349_2511 : f3_2349_2511.accept 3 ⟨⟨20480000000,30720000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2349_2406 done_f3_2413_2511 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
