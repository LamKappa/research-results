import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9939 : p0_9939.accept 0 ⟨⟨122880000000,133120000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9957 : p0_9957.accept 0 ⟨⟨122880000000,133120000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9939_9964 : f0_9939_9964.accept 0 ⟨⟨122880000000,133120000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9939 done_p0_9957 (by decide +kernel)
theorem done_p0_9969 : p0_9969.accept 0 ⟨⟨133120000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9939_9987 : f0_9939_9987.accept 0 ⟨⟨122880000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9939_9964 done_p0_9969 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
