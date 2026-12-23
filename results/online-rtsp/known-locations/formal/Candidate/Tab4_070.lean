import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_9091 : p4_9091.accept 4 ⟨⟨61440000000,66560000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9116 : p4_9116.accept 4 ⟨⟨61440000000,66560000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9091_9137 : f4_9091_9137.accept 4 ⟨⟨61440000000,66560000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9091 done_p4_9116 (by decide +kernel)
theorem done_p4_9143 : p4_9143.accept 4 ⟨⟨66560000000,69120000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9158 : p4_9158.accept 4 ⟨⟨69120000000,71680000000⟩,⟨184320000000,186880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9181 : p4_9181.accept 4 ⟨⟨69120000000,71680000000⟩,⟨186880000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9158_9203 : f4_9158_9203.accept 4 ⟨⟨69120000000,71680000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9158 done_p4_9181 (by decide +kernel)
theorem done_f4_9143_9203 : f4_9143_9203.accept 4 ⟨⟨66560000000,71680000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_9143 done_f4_9158_9203 (by decide +kernel)
theorem done_p4_9208 : p4_9208.accept 4 ⟨⟨66560000000,69120000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9228 : p4_9228.accept 4 ⟨⟨69120000000,71680000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9208_9238 : f4_9208_9238.accept 4 ⟨⟨66560000000,71680000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_9208 done_p4_9228 (by decide +kernel)
theorem done_f4_9143_9238 : f4_9143_9238.accept 4 ⟨⟨66560000000,71680000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_9143_9203 done_f4_9208_9238 (by decide +kernel)
theorem done_f4_9091_9238 : f4_9091_9238.accept 4 ⟨⟨61440000000,71680000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_9091_9137 done_f4_9143_9238 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
