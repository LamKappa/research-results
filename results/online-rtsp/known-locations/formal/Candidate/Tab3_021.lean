import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_2601 : p3_2601.accept 3 ⟨⟨20480000000,23040000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2618 : p3_2618.accept 3 ⟨⟨23040000000,25600000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2601_2640 : f3_2601_2640.accept 3 ⟨⟨20480000000,25600000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2601 done_p3_2618 (by decide +kernel)
theorem done_p3_2644 : p3_2644.accept 3 ⟨⟨20480000000,23040000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2653 : p3_2653.accept 3 ⟨⟨23040000000,25600000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2644_2669 : f3_2644_2669.accept 3 ⟨⟨20480000000,25600000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2644 done_p3_2653 (by decide +kernel)
theorem done_f3_2601_2669 : f3_2601_2669.accept 3 ⟨⟨20480000000,25600000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2601_2640 done_f3_2644_2669 (by decide +kernel)
theorem done_p3_2675 : p3_2675.accept 3 ⟨⟨25600000000,28160000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2694 : p3_2694.accept 3 ⟨⟨28160000000,30720000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2675_2711 : f3_2675_2711.accept 3 ⟨⟨25600000000,30720000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2675 done_p3_2694 (by decide +kernel)
theorem done_p3_2717 : p3_2717.accept 3 ⟨⟨25600000000,28160000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2738 : p3_2738.accept 3 ⟨⟨28160000000,30720000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2717_2756 : f3_2717_2756.accept 3 ⟨⟨25600000000,30720000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2717 done_p3_2738 (by decide +kernel)
theorem done_f3_2675_2756 : f3_2675_2756.accept 3 ⟨⟨25600000000,30720000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2675_2711 done_f3_2717_2756 (by decide +kernel)
theorem done_f3_2601_2756 : f3_2601_2756.accept 3 ⟨⟨20480000000,30720000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2601_2669 done_f3_2675_2756 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
