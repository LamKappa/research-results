import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_9325 : p5_9325.accept 5 ⟨⟨30720000000,35840000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9340 : p5_9340.accept 5 ⟨⟨30720000000,35840000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9325_9351 : f5_9325_9351.accept 5 ⟨⟨30720000000,35840000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9325 done_p5_9340 (by decide +kernel)
theorem done_p5_9356 : p5_9356.accept 5 ⟨⟨35840000000,40960000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9371 : p5_9371.accept 5 ⟨⟨35840000000,40960000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9356_9382 : f5_9356_9382.accept 5 ⟨⟨35840000000,40960000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9356 done_p5_9371 (by decide +kernel)
theorem done_f5_9325_9382 : f5_9325_9382.accept 5 ⟨⟨30720000000,40960000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9325_9351 done_f5_9356_9382 (by decide +kernel)
theorem done_p5_9388 : p5_9388.accept 5 ⟨⟨30720000000,35840000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9403 : p5_9403.accept 5 ⟨⟨30720000000,35840000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9388_9414 : f5_9388_9414.accept 5 ⟨⟨30720000000,35840000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9388 done_p5_9403 (by decide +kernel)
theorem done_p5_9419 : p5_9419.accept 5 ⟨⟨35840000000,40960000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9434 : p5_9434.accept 5 ⟨⟨35840000000,40960000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9419_9445 : f5_9419_9445.accept 5 ⟨⟨35840000000,40960000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9419 done_p5_9434 (by decide +kernel)
theorem done_f5_9388_9445 : f5_9388_9445.accept 5 ⟨⟨30720000000,40960000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9388_9414 done_f5_9419_9445 (by decide +kernel)
theorem done_f5_9325_9445 : f5_9325_9445.accept 5 ⟨⟨30720000000,40960000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_9325_9382 done_f5_9388_9445 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
