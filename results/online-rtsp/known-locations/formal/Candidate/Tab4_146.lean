import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_19033 : p4_19033.accept 4 ⟨⟨81920000000,87040000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19052 : p4_19052.accept 4 ⟨⟨81920000000,84480000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19077 : p4_19077.accept 4 ⟨⟨84480000000,87040000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19052_19087 : f4_19052_19087.accept 4 ⟨⟨81920000000,87040000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19052 done_p4_19077 (by decide +kernel)
theorem done_f4_19033_19087 : f4_19033_19087.accept 4 ⟨⟨81920000000,87040000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19033 done_f4_19052_19087 (by decide +kernel)
theorem done_p4_19092 : p4_19092.accept 4 ⟨⟨87040000000,89600000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19100 : p4_19100.accept 4 ⟨⟨89600000000,92160000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19092_19117 : f4_19092_19117.accept 4 ⟨⟨87040000000,92160000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19092 done_p4_19100 (by decide +kernel)
theorem done_p4_19122 : p4_19122.accept 4 ⟨⟨87040000000,89600000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19137 : p4_19137.accept 4 ⟨⟨89600000000,92160000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19122_19152 : f4_19122_19152.accept 4 ⟨⟨87040000000,92160000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_19122 done_p4_19137 (by decide +kernel)
theorem done_f4_19092_19152 : f4_19092_19152.accept 4 ⟨⟨87040000000,92160000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19092_19117 done_f4_19122_19152 (by decide +kernel)
theorem done_f4_19033_19152 : f4_19033_19152.accept 4 ⟨⟨81920000000,92160000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19033_19087 done_f4_19092_19152 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
