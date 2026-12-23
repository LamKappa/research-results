import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_7386 : p1_7386.accept 1 ⟨⟨61440000000,71680000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7412 : p1_7412.accept 1 ⟨⟨61440000000,66560000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7432 : p1_7432.accept 1 ⟨⟨66560000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7412_7442 : f1_7412_7442.accept 1 ⟨⟨61440000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7412 done_p1_7432 (by decide +kernel)
theorem done_f1_7386_7442 : f1_7386_7442.accept 1 ⟨⟨61440000000,71680000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7386 done_f1_7412_7442 (by decide +kernel)
theorem done_p1_7448 : p1_7448.accept 1 ⟨⟨71680000000,81920000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7466 : p1_7466.accept 1 ⟨⟨71680000000,81920000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7448_7477 : f1_7448_7477.accept 1 ⟨⟨71680000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7448 done_p1_7466 (by decide +kernel)
theorem done_f1_7386_7477 : f1_7386_7477.accept 1 ⟨⟨61440000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_7386_7442 done_f1_7448_7477 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
