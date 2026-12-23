import Candidate.Sheet5_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_7577 : p5_7577.accept 5 ⟨⟨35840000000,38400000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7592 : p5_7592.accept 5 ⟨⟨35840000000,38400000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7577_7603 : f5_7577_7603.accept 5 ⟨⟨35840000000,38400000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7577 done_p5_7592 (by decide +kernel)
theorem done_p5_7608 : p5_7608.accept 5 ⟨⟨38400000000,40960000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7623 : p5_7623.accept 5 ⟨⟨38400000000,40960000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7608_7634 : f5_7608_7634.accept 5 ⟨⟨38400000000,40960000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7608 done_p5_7623 (by decide +kernel)
theorem done_f5_7577_7634 : f5_7577_7634.accept 5 ⟨⟨35840000000,40960000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7577_7603 done_f5_7608_7634 (by decide +kernel)
theorem done_p5_7640 : p5_7640.accept 5 ⟨⟨35840000000,38400000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7655 : p5_7655.accept 5 ⟨⟨35840000000,38400000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7640_7666 : f5_7640_7666.accept 5 ⟨⟨35840000000,38400000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7640 done_p5_7655 (by decide +kernel)
theorem done_p5_7671 : p5_7671.accept 5 ⟨⟨38400000000,40960000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_7686 : p5_7686.accept 5 ⟨⟨38400000000,40960000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_7671_7697 : f5_7671_7697.accept 5 ⟨⟨38400000000,40960000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_7671 done_p5_7686 (by decide +kernel)
theorem done_f5_7640_7697 : f5_7640_7697.accept 5 ⟨⟨35840000000,40960000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_7640_7666 done_f5_7671_7697 (by decide +kernel)
theorem done_f5_7577_7697 : f5_7577_7697.accept 5 ⟨⟨35840000000,40960000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_7577_7634 done_f5_7640_7697 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
