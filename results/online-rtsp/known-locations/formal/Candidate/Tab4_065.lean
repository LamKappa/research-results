import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_8488 : p4_8488.accept 4 ⟨⟨51200000000,56320000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8511 : p4_8511.accept 4 ⟨⟨51200000000,56320000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8488_8522 : f4_8488_8522.accept 4 ⟨⟨51200000000,56320000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8488 done_p4_8511 (by decide +kernel)
theorem done_p4_8528 : p4_8528.accept 4 ⟨⟨56320000000,61440000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8548 : p4_8548.accept 4 ⟨⟨56320000000,61440000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8528_8563 : f4_8528_8563.accept 4 ⟨⟨56320000000,61440000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8528 done_p4_8548 (by decide +kernel)
theorem done_f4_8488_8563 : f4_8488_8563.accept 4 ⟨⟨51200000000,61440000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8488_8522 done_f4_8528_8563 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
