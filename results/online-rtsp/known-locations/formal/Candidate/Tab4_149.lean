import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_19429 : p4_19429.accept 4 ⟨⟨97280000000,99840000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19436 : p4_19436.accept 4 ⟨⟨99840000000,102400000000⟩,⟨215040000000,217600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19442 : p4_19442.accept 4 ⟨⟨99840000000,101120000000⟩,⟨217600000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19457 : p4_19457.accept 4 ⟨⟨101120000000,102400000000⟩,⟨217600000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19442_19466 : f4_19442_19466.accept 4 ⟨⟨99840000000,102400000000⟩,⟨217600000000,220160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19442 done_p4_19457 (by decide +kernel)
theorem done_f4_19436_19466 : f4_19436_19466.accept 4 ⟨⟨99840000000,102400000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19436 done_f4_19442_19466 (by decide +kernel)
theorem done_f4_19429_19466 : f4_19429_19466.accept 4 ⟨⟨97280000000,102400000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19429 done_f4_19436_19466 (by decide +kernel)
theorem done_p4_19471 : p4_19471.accept 4 ⟨⟨97280000000,99840000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19487 : p4_19487.accept 4 ⟨⟨99840000000,102400000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19471_19503 : f4_19471_19503.accept 4 ⟨⟨97280000000,102400000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19471 done_p4_19487 (by decide +kernel)
theorem done_f4_19429_19503 : f4_19429_19503.accept 4 ⟨⟨97280000000,102400000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19429_19466 done_f4_19471_19503 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
