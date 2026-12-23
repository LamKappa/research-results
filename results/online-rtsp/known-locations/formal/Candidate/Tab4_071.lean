import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_9245 : p4_9245.accept 4 ⟨⟨61440000000,66560000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9269 : p4_9269.accept 4 ⟨⟨61440000000,66560000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9245_9288 : f4_9245_9288.accept 4 ⟨⟨61440000000,66560000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9245 done_p4_9269 (by decide +kernel)
theorem done_p4_9293 : p4_9293.accept 4 ⟨⟨66560000000,71680000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9308 : p4_9308.accept 4 ⟨⟨66560000000,71680000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9293_9317 : f4_9293_9317.accept 4 ⟨⟨66560000000,71680000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9293 done_p4_9308 (by decide +kernel)
theorem done_f4_9245_9317 : f4_9245_9317.accept 4 ⟨⟨61440000000,71680000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9245_9288 done_f4_9293_9317 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
