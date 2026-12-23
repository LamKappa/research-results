import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_16389 : p4_16389.accept 4 ⟨⟨97280000000,99840000000⟩,⟨163840000000,166400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16405 : p4_16405.accept 4 ⟨⟨97280000000,98560000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16421 : p4_16421.accept 4 ⟨⟨98560000000,99840000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16405_16431 : f4_16405_16431.accept 4 ⟨⟨97280000000,99840000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16405 done_p4_16421 (by decide +kernel)
theorem done_f4_16389_16431 : f4_16389_16431.accept 4 ⟨⟨97280000000,99840000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16389 done_f4_16405_16431 (by decide +kernel)
theorem done_p4_16436 : p4_16436.accept 4 ⟨⟨99840000000,102400000000⟩,⟨163840000000,166400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16451 : p4_16451.accept 4 ⟨⟨99840000000,102400000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16436_16462 : f4_16436_16462.accept 4 ⟨⟨99840000000,102400000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16436 done_p4_16451 (by decide +kernel)
theorem done_f4_16389_16462 : f4_16389_16462.accept 4 ⟨⟨97280000000,102400000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_16389_16431 done_f4_16436_16462 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
