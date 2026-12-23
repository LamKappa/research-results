import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_8685 : p5_8685.accept 5 ⟨⟨20480000000,25600000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8700 : p5_8700.accept 5 ⟨⟨20480000000,25600000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8685_8711 : f5_8685_8711.accept 5 ⟨⟨20480000000,25600000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8685 done_p5_8700 (by decide +kernel)
theorem done_p5_8716 : p5_8716.accept 5 ⟨⟨25600000000,30720000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8731 : p5_8731.accept 5 ⟨⟨25600000000,30720000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8716_8742 : f5_8716_8742.accept 5 ⟨⟨25600000000,30720000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8716 done_p5_8731 (by decide +kernel)
theorem done_f5_8685_8742 : f5_8685_8742.accept 5 ⟨⟨20480000000,30720000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8685_8711 done_f5_8716_8742 (by decide +kernel)
theorem done_p5_8748 : p5_8748.accept 5 ⟨⟨20480000000,25600000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8763 : p5_8763.accept 5 ⟨⟨20480000000,25600000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8748_8774 : f5_8748_8774.accept 5 ⟨⟨20480000000,25600000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8748 done_p5_8763 (by decide +kernel)
theorem done_p5_8779 : p5_8779.accept 5 ⟨⟨25600000000,30720000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_8794 : p5_8794.accept 5 ⟨⟨25600000000,30720000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_8779_8805 : f5_8779_8805.accept 5 ⟨⟨25600000000,30720000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_8779 done_p5_8794 (by decide +kernel)
theorem done_f5_8748_8805 : f5_8748_8805.accept 5 ⟨⟨20480000000,30720000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_8748_8774 done_f5_8779_8805 (by decide +kernel)
theorem done_f5_8685_8805 : f5_8685_8805.accept 5 ⟨⟨20480000000,30720000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_8685_8742 done_f5_8748_8805 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
