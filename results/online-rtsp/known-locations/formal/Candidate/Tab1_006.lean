import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_731 : p1_731.accept 1 ⟨⟨10240000000,15360000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_750 : p1_750.accept 1 ⟨⟨10240000000,15360000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_731_763 : f1_731_763.accept 1 ⟨⟨10240000000,15360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_731 done_p1_750 (by decide +kernel)
theorem done_p1_770 : p1_770.accept 1 ⟨⟨15360000000,17920000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_795 : p1_795.accept 1 ⟨⟨17920000000,20480000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_808 : p1_808.accept 1 ⟨⟨17920000000,20480000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_795_819 : f1_795_819.accept 1 ⟨⟨17920000000,20480000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_795 done_p1_808 (by decide +kernel)
theorem done_f1_770_819 : f1_770_819.accept 1 ⟨⟨15360000000,20480000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_770 done_f1_795_819 (by decide +kernel)
theorem done_p1_823 : p1_823.accept 1 ⟨⟨15360000000,17920000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_832 : p1_832.accept 1 ⟨⟨17920000000,20480000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_823_854 : f1_823_854.accept 1 ⟨⟨15360000000,20480000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_823 done_p1_832 (by decide +kernel)
theorem done_f1_770_854 : f1_770_854.accept 1 ⟨⟨15360000000,20480000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_770_819 done_f1_823_854 (by decide +kernel)
theorem done_f1_731_854 : f1_731_854.accept 1 ⟨⟨10240000000,20480000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_731_763 done_f1_770_854 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
