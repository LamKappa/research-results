import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_21509 : p4_21509.accept 4 ⟨⟨133120000000,138240000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21536 : p4_21536.accept 4 ⟨⟨133120000000,138240000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21509_21558 : f4_21509_21558.accept 4 ⟨⟨133120000000,138240000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21509 done_p4_21536 (by decide +kernel)
theorem done_p4_21563 : p4_21563.accept 4 ⟨⟨138240000000,143360000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21576 : p4_21576.accept 4 ⟨⟨138240000000,143360000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21563_21587 : f4_21563_21587.accept 4 ⟨⟨138240000000,143360000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21563 done_p4_21576 (by decide +kernel)
theorem done_f4_21509_21587 : f4_21509_21587.accept 4 ⟨⟨133120000000,143360000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21509_21558 done_f4_21563_21587 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
