import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_8939 : p1_8939.accept 1 ⟨⟨61440000000,66560000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8956 : p1_8956.accept 1 ⟨⟨61440000000,66560000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8939_8967 : f1_8939_8967.accept 1 ⟨⟨61440000000,66560000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8939 done_p1_8956 (by decide +kernel)
theorem done_p1_8972 : p1_8972.accept 1 ⟨⟨66560000000,71680000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8991 : p1_8991.accept 1 ⟨⟨66560000000,71680000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8972_9002 : f1_8972_9002.accept 1 ⟨⟨66560000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8972 done_p1_8991 (by decide +kernel)
theorem done_f1_8939_9002 : f1_8939_9002.accept 1 ⟨⟨61440000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8939_8967 done_f1_8972_9002 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
