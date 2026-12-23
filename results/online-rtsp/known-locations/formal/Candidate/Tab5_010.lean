import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_1269 : p5_1269.accept 5 ⟨⟨10240000000,12800000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1284 : p5_1284.accept 5 ⟨⟨10240000000,12800000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1269_1295 : f5_1269_1295.accept 5 ⟨⟨10240000000,12800000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1269 done_p5_1284 (by decide +kernel)
theorem done_p5_1300 : p5_1300.accept 5 ⟨⟨12800000000,15360000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1317 : p5_1317.accept 5 ⟨⟨12800000000,15360000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1300_1328 : f5_1300_1328.accept 5 ⟨⟨12800000000,15360000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1300 done_p5_1317 (by decide +kernel)
theorem done_f5_1269_1328 : f5_1269_1328.accept 5 ⟨⟨10240000000,15360000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1269_1295 done_f5_1300_1328 (by decide +kernel)
theorem done_p5_1334 : p5_1334.accept 5 ⟨⟨10240000000,12800000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1349 : p5_1349.accept 5 ⟨⟨10240000000,12800000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1334_1360 : f5_1334_1360.accept 5 ⟨⟨10240000000,12800000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1334 done_p5_1349 (by decide +kernel)
theorem done_p5_1365 : p5_1365.accept 5 ⟨⟨12800000000,15360000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1380 : p5_1380.accept 5 ⟨⟨12800000000,15360000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1365_1391 : f5_1365_1391.accept 5 ⟨⟨12800000000,15360000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1365 done_p5_1380 (by decide +kernel)
theorem done_f5_1334_1391 : f5_1334_1391.accept 5 ⟨⟨10240000000,15360000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1334_1360 done_f5_1365_1391 (by decide +kernel)
theorem done_f5_1269_1391 : f5_1269_1391.accept 5 ⟨⟨10240000000,15360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_1269_1328 done_f5_1334_1391 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
