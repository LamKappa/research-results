import Candidate.Sheet0_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_10433 : p0_10433.accept 0 ⟨⟨122880000000,133120000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10449 : p0_10449.accept 0 ⟨⟨133120000000,138240000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10454 : p0_10454.accept 0 ⟨⟨138240000000,143360000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10449_10474 : f0_10449_10474.accept 0 ⟨⟨133120000000,143360000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10449 done_p0_10454 (by decide +kernel)
theorem done_p0_10478 : p0_10478.accept 0 ⟨⟨133120000000,143360000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10449_10487 : f0_10449_10487.accept 0 ⟨⟨133120000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10449_10474 done_p0_10478 (by decide +kernel)
theorem done_f0_10433_10487 : f0_10433_10487.accept 0 ⟨⟨122880000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10433 done_f0_10449_10487 (by decide +kernel)
theorem done_p0_10492 : p0_10492.accept 0 ⟨⟨122880000000,133120000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10519 : p0_10519.accept 0 ⟨⟨133120000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10492_10530 : f0_10492_10530.accept 0 ⟨⟨122880000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10492 done_p0_10519 (by decide +kernel)
theorem done_f0_10433_10530 : f0_10433_10530.accept 0 ⟨⟨122880000000,143360000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10433_10487 done_f0_10492_10530 (by decide +kernel)
theorem done_p0_10534 : p0_10534.accept 0 ⟨⟨143360000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10433_10545 : f0_10433_10545.accept 0 ⟨⟨122880000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10433_10530 done_p0_10534 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
