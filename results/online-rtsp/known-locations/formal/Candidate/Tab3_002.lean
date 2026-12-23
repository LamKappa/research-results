import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_151 : p3_151.accept 3 ⟨⟨5120000000,10240000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_166 : p3_166.accept 3 ⟨⟨5120000000,10240000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_151_177 : f3_151_177.accept 3 ⟨⟨5120000000,10240000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_151 done_p3_166 (by decide +kernel)
theorem done_p3_182 : p3_182.accept 3 ⟨⟨5120000000,10240000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_197 : p3_197.accept 3 ⟨⟨5120000000,10240000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_182_208 : f3_182_208.accept 3 ⟨⟨5120000000,10240000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_182 done_p3_197 (by decide +kernel)
theorem done_f3_151_208 : f3_151_208.accept 3 ⟨⟨5120000000,10240000000⟩,⟨163840000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_151_177 done_f3_182_208 (by decide +kernel)
theorem done_p3_214 : p3_214.accept 3 ⟨⟨5120000000,10240000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_229 : p3_229.accept 3 ⟨⟨5120000000,10240000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_214_240 : f3_214_240.accept 3 ⟨⟨5120000000,10240000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_214 done_p3_229 (by decide +kernel)
theorem done_p3_245 : p3_245.accept 3 ⟨⟨5120000000,10240000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_260 : p3_260.accept 3 ⟨⟨5120000000,10240000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_245_271 : f3_245_271.accept 3 ⟨⟨5120000000,10240000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_245 done_p3_260 (by decide +kernel)
theorem done_f3_214_271 : f3_214_271.accept 3 ⟨⟨5120000000,10240000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_214_240 done_f3_245_271 (by decide +kernel)
theorem done_f3_151_271 : f3_151_271.accept 3 ⟨⟨5120000000,10240000000⟩,⟨163840000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_151_208 done_f3_214_271 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
