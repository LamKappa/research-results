import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_13229 : p4_13229.accept 4 ⟨⟨81920000000,87040000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13255 : p4_13255.accept 4 ⟨⟨87040000000,92160000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13270 : p4_13270.accept 4 ⟨⟨87040000000,92160000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13255_13281 : f4_13255_13281.accept 4 ⟨⟨87040000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_13255 done_p4_13270 (by decide +kernel)
theorem done_f4_13229_13281 : f4_13229_13281.accept 4 ⟨⟨81920000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13229 done_f4_13255_13281 (by decide +kernel)
theorem done_p4_13287 : p4_13287.accept 4 ⟨⟨81920000000,87040000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13307 : p4_13307.accept 4 ⟨⟨81920000000,84480000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13328 : p4_13328.accept 4 ⟨⟨84480000000,87040000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13307_13339 : f4_13307_13339.accept 4 ⟨⟨81920000000,87040000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13307 done_p4_13328 (by decide +kernel)
theorem done_f4_13287_13339 : f4_13287_13339.accept 4 ⟨⟨81920000000,87040000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_13287 done_f4_13307_13339 (by decide +kernel)
theorem done_p4_13344 : p4_13344.accept 4 ⟨⟨87040000000,92160000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13364 : p4_13364.accept 4 ⟨⟨87040000000,89600000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13379 : p4_13379.accept 4 ⟨⟨89600000000,92160000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13364_13388 : f4_13364_13388.accept 4 ⟨⟨87040000000,92160000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13364 done_p4_13379 (by decide +kernel)
theorem done_f4_13344_13388 : f4_13344_13388.accept 4 ⟨⟨87040000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_13344 done_f4_13364_13388 (by decide +kernel)
theorem done_f4_13287_13388 : f4_13287_13388.accept 4 ⟨⟨81920000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_13287_13339 done_f4_13344_13388 (by decide +kernel)
theorem done_f4_13229_13388 : f4_13229_13388.accept 4 ⟨⟨81920000000,92160000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13229_13281 done_f4_13287_13388 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
