import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_3968 : p3_3968.accept 3 ⟨⟨30720000000,35840000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3991 : p3_3991.accept 3 ⟨⟨30720000000,35840000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3968_4004 : f3_3968_4004.accept 3 ⟨⟨30720000000,35840000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_3968 done_p3_3991 (by decide +kernel)
theorem done_p3_4010 : p3_4010.accept 3 ⟨⟨35840000000,38400000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4034 : p3_4034.accept 3 ⟨⟨38400000000,40960000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4047 : p3_4047.accept 3 ⟨⟨38400000000,40960000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4034_4058 : f3_4034_4058.accept 3 ⟨⟨38400000000,40960000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4034 done_p3_4047 (by decide +kernel)
theorem done_f3_4010_4058 : f3_4010_4058.accept 3 ⟨⟨35840000000,40960000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_4010 done_f3_4034_4058 (by decide +kernel)
theorem done_p3_4063 : p3_4063.accept 3 ⟨⟨35840000000,38400000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4081 : p3_4081.accept 3 ⟨⟨38400000000,40960000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4063_4099 : f3_4063_4099.accept 3 ⟨⟨35840000000,40960000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_4063 done_p3_4081 (by decide +kernel)
theorem done_f3_4010_4099 : f3_4010_4099.accept 3 ⟨⟨35840000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_4010_4058 done_f3_4063_4099 (by decide +kernel)
theorem done_f3_3968_4099 : f3_3968_4099.accept 3 ⟨⟨30720000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3968_4004 done_f3_4010_4099 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
