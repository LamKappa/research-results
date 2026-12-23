import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_19511 : p4_19511.accept 4 ⟨⟨81920000000,84480000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19531 : p4_19531.accept 4 ⟨⟨84480000000,87040000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19511_19548 : f4_19511_19548.accept 4 ⟨⟨81920000000,87040000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19511 done_p4_19531 (by decide +kernel)
theorem done_p4_19552 : p4_19552.accept 4 ⟨⟨81920000000,84480000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19561 : p4_19561.accept 4 ⟨⟨84480000000,87040000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19552_19579 : f4_19552_19579.accept 4 ⟨⟨81920000000,87040000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19552 done_p4_19561 (by decide +kernel)
theorem done_f4_19511_19579 : f4_19511_19579.accept 4 ⟨⟨81920000000,87040000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19511_19548 done_f4_19552_19579 (by decide +kernel)
theorem done_p4_19585 : p4_19585.accept 4 ⟨⟨87040000000,89600000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19605 : p4_19605.accept 4 ⟨⟨89600000000,92160000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19585_19623 : f4_19585_19623.accept 4 ⟨⟨87040000000,92160000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19585 done_p4_19605 (by decide +kernel)
theorem done_p4_19628 : p4_19628.accept 4 ⟨⟨87040000000,89600000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19650 : p4_19650.accept 4 ⟨⟨89600000000,92160000000⟩,⟨230400000000,232960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19665 : p4_19665.accept 4 ⟨⟨89600000000,92160000000⟩,⟨232960000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19650_19676 : f4_19650_19676.accept 4 ⟨⟨89600000000,92160000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19650 done_p4_19665 (by decide +kernel)
theorem done_f4_19628_19676 : f4_19628_19676.accept 4 ⟨⟨87040000000,92160000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19628 done_f4_19650_19676 (by decide +kernel)
theorem done_f4_19585_19676 : f4_19585_19676.accept 4 ⟨⟨87040000000,92160000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19585_19623 done_f4_19628_19676 (by decide +kernel)
theorem done_f4_19511_19676 : f4_19511_19676.accept 4 ⟨⟨81920000000,92160000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19511_19579 done_f4_19585_19676 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
