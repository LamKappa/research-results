import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_4530 : p2_4530.accept 2 ⟨⟨117760000000,120320000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4545 : p2_4545.accept 2 ⟨⟨120320000000,122880000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4554 : p2_4554.accept 2 ⟨⟨120320000000,121600000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4569 : p2_4569.accept 2 ⟨⟨121600000000,122880000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4554_4581 : f2_4554_4581.accept 2 ⟨⟨120320000000,122880000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4554 done_p2_4569 (by decide +kernel)
theorem done_f2_4545_4581 : f2_4545_4581.accept 2 ⟨⟨120320000000,122880000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4545 done_f2_4554_4581 (by decide +kernel)
theorem done_f2_4530_4581 : f2_4530_4581.accept 2 ⟨⟨117760000000,122880000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4530 done_f2_4545_4581 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
