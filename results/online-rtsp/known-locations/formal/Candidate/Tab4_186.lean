import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_24270 : p4_24270.accept 4 ⟨⟨81920000000,87040000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24283 : p4_24283.accept 4 ⟨⟨87040000000,92160000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24270_24298 : f4_24270_24298.accept 4 ⟨⟨81920000000,92160000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24270 done_p4_24283 (by decide +kernel)
theorem done_p4_24303 : p4_24303.accept 4 ⟨⟨81920000000,87040000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24320 : p4_24320.accept 4 ⟨⟨87040000000,92160000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24303_24331 : f4_24303_24331.accept 4 ⟨⟨81920000000,92160000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24303 done_p4_24320 (by decide +kernel)
theorem done_f4_24270_24331 : f4_24270_24331.accept 4 ⟨⟨81920000000,92160000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24270_24298 done_f4_24303_24331 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
