import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_17007 : p4_17007.accept 4 ⟨⟨81920000000,87040000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17026 : p4_17026.accept 4 ⟨⟨81920000000,87040000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17007_17047 : f4_17007_17047.accept 4 ⟨⟨81920000000,87040000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17007 done_p4_17026 (by decide +kernel)
theorem done_p4_17052 : p4_17052.accept 4 ⟨⟨87040000000,92160000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17073 : p4_17073.accept 4 ⟨⟨87040000000,92160000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17052_17090 : f4_17052_17090.accept 4 ⟨⟨87040000000,92160000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17052 done_p4_17073 (by decide +kernel)
theorem done_f4_17007_17090 : f4_17007_17090.accept 4 ⟨⟨81920000000,92160000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17007_17047 done_f4_17052_17090 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
