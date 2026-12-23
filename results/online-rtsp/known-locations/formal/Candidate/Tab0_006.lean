import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_711 : p0_711.accept 0 ⟨⟨10240000000,15360000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_732 : p0_732.accept 0 ⟨⟨10240000000,15360000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_711_749 : f0_711_749.accept 0 ⟨⟨10240000000,15360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_711 done_p0_732 (by decide +kernel)
theorem done_p0_756 : p0_756.accept 0 ⟨⟨15360000000,17920000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_777 : p0_777.accept 0 ⟨⟨17920000000,20480000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_756_789 : f0_756_789.accept 0 ⟨⟨15360000000,20480000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_756 done_p0_777 (by decide +kernel)
theorem done_p0_795 : p0_795.accept 0 ⟨⟨15360000000,17920000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_817 : p0_817.accept 0 ⟨⟨17920000000,20480000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_795_826 : f0_795_826.accept 0 ⟨⟨15360000000,20480000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_795 done_p0_817 (by decide +kernel)
theorem done_f0_756_826 : f0_756_826.accept 0 ⟨⟨15360000000,20480000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_756_789 done_f0_795_826 (by decide +kernel)
theorem done_f0_711_826 : f0_711_826.accept 0 ⟨⟨10240000000,20480000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_711_749 done_f0_756_826 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
