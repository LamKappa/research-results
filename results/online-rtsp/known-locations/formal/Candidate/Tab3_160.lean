import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_20406 : p3_20406.accept 3 ⟨⟨133120000000,138240000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20421 : p3_20421.accept 3 ⟨⟨133120000000,138240000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20406_20432 : f3_20406_20432.accept 3 ⟨⟨133120000000,138240000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20406 done_p3_20421 (by decide +kernel)
theorem done_p3_20437 : p3_20437.accept 3 ⟨⟨138240000000,143360000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20406_20457 : f3_20406_20457.accept 3 ⟨⟨133120000000,143360000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20406_20432 done_p3_20437 (by decide +kernel)
theorem done_p3_20463 : p3_20463.accept 3 ⟨⟨133120000000,138240000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20489 : p3_20489.accept 3 ⟨⟨138240000000,143360000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20463_20506 : f3_20463_20506.accept 3 ⟨⟨133120000000,143360000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20463 done_p3_20489 (by decide +kernel)
theorem done_f3_20406_20506 : f3_20406_20506.accept 3 ⟨⟨133120000000,143360000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20406_20457 done_f3_20463_20506 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
