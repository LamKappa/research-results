import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_23522 : p4_23522.accept 4 ⟨⟨92160000000,94720000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23537 : p4_23537.accept 4 ⟨⟨94720000000,97280000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23522_23557 : f4_23522_23557.accept 4 ⟨⟨92160000000,97280000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23522 done_p4_23537 (by decide +kernel)
theorem done_p4_23561 : p4_23561.accept 4 ⟨⟨92160000000,94720000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23570 : p4_23570.accept 4 ⟨⟨94720000000,97280000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23561_23586 : f4_23561_23586.accept 4 ⟨⟨92160000000,97280000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23561 done_p4_23570 (by decide +kernel)
theorem done_f4_23522_23586 : f4_23522_23586.accept 4 ⟨⟨92160000000,97280000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23522_23557 done_f4_23561_23586 (by decide +kernel)
theorem done_p4_23591 : p4_23591.accept 4 ⟨⟨97280000000,102400000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23612 : p4_23612.accept 4 ⟨⟨97280000000,99840000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23631 : p4_23631.accept 4 ⟨⟨99840000000,102400000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23612_23635 : f4_23612_23635.accept 4 ⟨⟨97280000000,102400000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23612 done_p4_23631 (by decide +kernel)
theorem done_f4_23591_23635 : f4_23591_23635.accept 4 ⟨⟨97280000000,102400000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23591 done_f4_23612_23635 (by decide +kernel)
theorem done_f4_23522_23635 : f4_23522_23635.accept 4 ⟨⟨92160000000,102400000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_23522_23586 done_f4_23591_23635 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
