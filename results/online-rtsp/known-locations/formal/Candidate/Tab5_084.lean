import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_10606 : p5_10606.accept 5 ⟨⟨40960000000,46080000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10617 : p5_10617.accept 5 ⟨⟨40960000000,46080000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10606_10633 : f5_10606_10633.accept 5 ⟨⟨40960000000,46080000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10606 done_p5_10617 (by decide +kernel)
theorem done_p5_10637 : p5_10637.accept 5 ⟨⟨46080000000,51200000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10606_10652 : f5_10606_10652.accept 5 ⟨⟨40960000000,51200000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10606_10633 done_p5_10637 (by decide +kernel)
theorem done_p5_10658 : p5_10658.accept 5 ⟨⟨40960000000,46080000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10674 : p5_10674.accept 5 ⟨⟨40960000000,43520000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10691 : p5_10691.accept 5 ⟨⟨43520000000,46080000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10674_10700 : f5_10674_10700.accept 5 ⟨⟨40960000000,46080000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_10674 done_p5_10691 (by decide +kernel)
theorem done_f5_10658_10700 : f5_10658_10700.accept 5 ⟨⟨40960000000,46080000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10658 done_f5_10674_10700 (by decide +kernel)
theorem done_p5_10705 : p5_10705.accept 5 ⟨⟨46080000000,51200000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10724 : p5_10724.accept 5 ⟨⟨46080000000,51200000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10705_10739 : f5_10705_10739.accept 5 ⟨⟨46080000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10705 done_p5_10724 (by decide +kernel)
theorem done_f5_10658_10739 : f5_10658_10739.accept 5 ⟨⟨40960000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10658_10700 done_f5_10705_10739 (by decide +kernel)
theorem done_f5_10606_10739 : f5_10606_10739.accept 5 ⟨⟨40960000000,51200000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_10606_10652 done_f5_10658_10739 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
