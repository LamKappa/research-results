import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_17035 : p3_17035.accept 3 ⟨⟨81920000000,84480000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17058 : p3_17058.accept 3 ⟨⟨84480000000,87040000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17035_17066 : f3_17035_17066.accept 3 ⟨⟨81920000000,87040000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17035 done_p3_17058 (by decide +kernel)
theorem done_p3_17070 : p3_17070.accept 3 ⟨⟨81920000000,87040000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17035_17087 : f3_17035_17087.accept 3 ⟨⟨81920000000,87040000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17035_17066 done_p3_17070 (by decide +kernel)
theorem done_p3_17093 : p3_17093.accept 3 ⟨⟨87040000000,89600000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17108 : p3_17108.accept 3 ⟨⟨89600000000,92160000000⟩,⟨133120000000,135680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17123 : p3_17123.accept 3 ⟨⟨89600000000,90880000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17136 : p3_17136.accept 3 ⟨⟨90880000000,92160000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17123_17147 : f3_17123_17147.accept 3 ⟨⟨89600000000,92160000000⟩,⟨135680000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17123 done_p3_17136 (by decide +kernel)
theorem done_f3_17108_17147 : f3_17108_17147.accept 3 ⟨⟨89600000000,92160000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17108 done_f3_17123_17147 (by decide +kernel)
theorem done_f3_17093_17147 : f3_17093_17147.accept 3 ⟨⟨87040000000,92160000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17093 done_f3_17108_17147 (by decide +kernel)
theorem done_p3_17151 : p3_17151.accept 3 ⟨⟨87040000000,89600000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17160 : p3_17160.accept 3 ⟨⟨89600000000,92160000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17151_17182 : f3_17151_17182.accept 3 ⟨⟨87040000000,92160000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_17151 done_p3_17160 (by decide +kernel)
theorem done_f3_17093_17182 : f3_17093_17182.accept 3 ⟨⟨87040000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_17093_17147 done_f3_17151_17182 (by decide +kernel)
theorem done_f3_17035_17182 : f3_17035_17182.accept 3 ⟨⟨81920000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17035_17087 done_f3_17093_17182 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
