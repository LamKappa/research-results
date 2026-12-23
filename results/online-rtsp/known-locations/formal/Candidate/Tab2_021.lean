import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_2478 : p2_2478.accept 2 ⟨⟨40960000000,51200000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2487 : p2_2487.accept 2 ⟨⟨51200000000,61440000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2512 : p2_2512.accept 2 ⟨⟨51200000000,56320000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2520 : p2_2520.accept 2 ⟨⟨56320000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2512_2537 : f2_2512_2537.accept 2 ⟨⟨51200000000,61440000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2512 done_p2_2520 (by decide +kernel)
theorem done_f2_2487_2537 : f2_2487_2537.accept 2 ⟨⟨51200000000,61440000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2487 done_f2_2512_2537 (by decide +kernel)
theorem done_f2_2478_2537 : f2_2478_2537.accept 2 ⟨⟨40960000000,61440000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2478 done_f2_2487_2537 (by decide +kernel)
theorem done_p2_2541 : p2_2541.accept 2 ⟨⟨40960000000,51200000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2554 : p2_2554.accept 2 ⟨⟨51200000000,61440000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2573 : p2_2573.accept 2 ⟨⟨51200000000,61440000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2554_2590 : f2_2554_2590.accept 2 ⟨⟨51200000000,61440000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2554 done_p2_2573 (by decide +kernel)
theorem done_f2_2541_2590 : f2_2541_2590.accept 2 ⟨⟨40960000000,61440000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2541 done_f2_2554_2590 (by decide +kernel)
theorem done_f2_2478_2590 : f2_2478_2590.accept 2 ⟨⟨40960000000,61440000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2478_2537 done_f2_2541_2590 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
