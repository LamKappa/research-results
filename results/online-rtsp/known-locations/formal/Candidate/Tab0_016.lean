import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_2059 : p0_2059.accept 0 ⟨⟨20480000000,30720000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2074 : p0_2074.accept 0 ⟨⟨20480000000,25600000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2089 : p0_2089.accept 0 ⟨⟨25600000000,30720000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2074_2099 : f0_2074_2099.accept 0 ⟨⟨20480000000,30720000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_2074 done_p0_2089 (by decide +kernel)
theorem done_f0_2059_2099 : f0_2059_2099.accept 0 ⟨⟨20480000000,30720000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2059 done_f0_2074_2099 (by decide +kernel)
theorem done_p0_2104 : p0_2104.accept 0 ⟨⟨30720000000,40960000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2119 : p0_2119.accept 0 ⟨⟨30720000000,40960000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2104_2134 : f0_2104_2134.accept 0 ⟨⟨30720000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2104 done_p0_2119 (by decide +kernel)
theorem done_f0_2059_2134 : f0_2059_2134.accept 0 ⟨⟨20480000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2059_2099 done_f0_2104_2134 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
