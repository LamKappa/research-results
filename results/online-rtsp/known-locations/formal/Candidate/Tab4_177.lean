import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_23098 : p4_23098.accept 4 ⟨⟨81920000000,87040000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23123 : p4_23123.accept 4 ⟨⟨87040000000,92160000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23138 : p4_23138.accept 4 ⟨⟨87040000000,92160000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23123_23149 : f4_23123_23149.accept 4 ⟨⟨87040000000,92160000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23123 done_p4_23138 (by decide +kernel)
theorem done_f4_23098_23149 : f4_23098_23149.accept 4 ⟨⟨81920000000,92160000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23098 done_f4_23123_23149 (by decide +kernel)
theorem done_p4_23155 : p4_23155.accept 4 ⟨⟨81920000000,87040000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23168 : p4_23168.accept 4 ⟨⟨81920000000,87040000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23155_23179 : f4_23155_23179.accept 4 ⟨⟨81920000000,87040000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23155 done_p4_23168 (by decide +kernel)
theorem done_p4_23184 : p4_23184.accept 4 ⟨⟨87040000000,92160000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23199 : p4_23199.accept 4 ⟨⟨87040000000,92160000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23184_23210 : f4_23184_23210.accept 4 ⟨⟨87040000000,92160000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23184 done_p4_23199 (by decide +kernel)
theorem done_f4_23155_23210 : f4_23155_23210.accept 4 ⟨⟨81920000000,92160000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_23155_23179 done_f4_23184_23210 (by decide +kernel)
theorem done_f4_23098_23210 : f4_23098_23210.accept 4 ⟨⟨81920000000,92160000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23098_23149 done_f4_23155_23210 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
