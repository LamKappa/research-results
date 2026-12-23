import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_24139 : p4_24139.accept 4 ⟨⟨112640000000,117760000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24164 : p4_24164.accept 4 ⟨⟨117760000000,122880000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24189 : p4_24189.accept 4 ⟨⟨117760000000,122880000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24164_24206 : f4_24164_24206.accept 4 ⟨⟨117760000000,122880000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24164 done_p4_24189 (by decide +kernel)
theorem done_f4_24139_24206 : f4_24139_24206.accept 4 ⟨⟨112640000000,122880000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24139 done_f4_24164_24206 (by decide +kernel)
theorem done_p4_24211 : p4_24211.accept 4 ⟨⟨112640000000,117760000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24235 : p4_24235.accept 4 ⟨⟨117760000000,122880000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24250 : p4_24250.accept 4 ⟨⟨117760000000,122880000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24235_24261 : f4_24235_24261.accept 4 ⟨⟨117760000000,122880000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24235 done_p4_24250 (by decide +kernel)
theorem done_f4_24211_24261 : f4_24211_24261.accept 4 ⟨⟨112640000000,122880000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24211 done_f4_24235_24261 (by decide +kernel)
theorem done_f4_24139_24261 : f4_24139_24261.accept 4 ⟨⟨112640000000,122880000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24139_24206 done_f4_24211_24261 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
