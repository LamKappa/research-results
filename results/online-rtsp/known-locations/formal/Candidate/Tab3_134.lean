import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_17252 : p3_17252.accept 3 ⟨⟨92160000000,94720000000⟩,⟨133120000000,135680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17270 : p3_17270.accept 3 ⟨⟨92160000000,94720000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17252_17290 : f3_17252_17290.accept 3 ⟨⟨92160000000,94720000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17252 done_p3_17270 (by decide +kernel)
theorem done_p3_17293 : p3_17293.accept 3 ⟨⟨94720000000,97280000000⟩,⟨133120000000,135680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17300 : p3_17300.accept 3 ⟨⟨94720000000,96000000000⟩,⟨135680000000,136960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17315 : p3_17315.accept 3 ⟨⟨94720000000,96000000000⟩,⟨136960000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17300_17326 : f3_17300_17326.accept 3 ⟨⟨94720000000,96000000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17300 done_p3_17315 (by decide +kernel)
theorem done_p3_17327 : p3_17327.accept 3 ⟨⟨96000000000,97280000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17300_17327 : f3_17300_17327.accept 3 ⟨⟨94720000000,97280000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17300_17326 done_p3_17327 (by decide +kernel)
theorem done_f3_17293_17327 : f3_17293_17327.accept 3 ⟨⟨94720000000,97280000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17293 done_f3_17300_17327 (by decide +kernel)
theorem done_f3_17252_17327 : f3_17252_17327.accept 3 ⟨⟨92160000000,97280000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17252_17290 done_f3_17293_17327 (by decide +kernel)
theorem done_p3_17334 : p3_17334.accept 3 ⟨⟨92160000000,93440000000⟩,⟨138240000000,140800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17346 : p3_17346.accept 3 ⟨⟨93440000000,94720000000⟩,⟨138240000000,139520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17363 : p3_17363.accept 3 ⟨⟨93440000000,94720000000⟩,⟨139520000000,140800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17346_17374 : f3_17346_17374.accept 3 ⟨⟨93440000000,94720000000⟩,⟨138240000000,140800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17346 done_p3_17363 (by decide +kernel)
theorem done_f3_17334_17374 : f3_17334_17374.accept 3 ⟨⟨92160000000,94720000000⟩,⟨138240000000,140800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17334 done_f3_17346_17374 (by decide +kernel)
theorem done_p3_17379 : p3_17379.accept 3 ⟨⟨92160000000,93440000000⟩,⟨140800000000,142080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17397 : p3_17397.accept 3 ⟨⟨92160000000,93440000000⟩,⟨142080000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17379_17406 : f3_17379_17406.accept 3 ⟨⟨92160000000,93440000000⟩,⟨140800000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17379 done_p3_17397 (by decide +kernel)
theorem done_p3_17409 : p3_17409.accept 3 ⟨⟨93440000000,94720000000⟩,⟨140800000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17379_17411 : f3_17379_17411.accept 3 ⟨⟨92160000000,94720000000⟩,⟨140800000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17379_17406 done_p3_17409 (by decide +kernel)
theorem done_f3_17334_17411 : f3_17334_17411.accept 3 ⟨⟨92160000000,94720000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17334_17374 done_f3_17379_17411 (by decide +kernel)
theorem done_p3_17416 : p3_17416.accept 3 ⟨⟨94720000000,97280000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17334_17428 : f3_17334_17428.accept 3 ⟨⟨92160000000,97280000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17334_17411 done_p3_17416 (by decide +kernel)
theorem done_f3_17252_17428 : f3_17252_17428.accept 3 ⟨⟨92160000000,97280000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17252_17327 done_f3_17334_17428 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
