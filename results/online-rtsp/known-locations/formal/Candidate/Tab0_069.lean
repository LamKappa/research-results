import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_8406 : p0_8406.accept 0 ⟨⟨112640000000,122880000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8417 : p0_8417.accept 0 ⟨⟨112640000000,117760000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_8443 : p0_8443.accept 0 ⟨⟨112640000000,117760000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8417_8456 : f0_8417_8456.accept 0 ⟨⟨112640000000,117760000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8417 done_p0_8443 (by decide +kernel)
theorem done_p0_8459 : p0_8459.accept 0 ⟨⟨117760000000,122880000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_8417_8469 : f0_8417_8469.accept 0 ⟨⟨112640000000,122880000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_8417_8456 done_p0_8459 (by decide +kernel)
theorem done_f0_8406_8469 : f0_8406_8469.accept 0 ⟨⟨112640000000,122880000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_8406 done_f0_8417_8469 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
