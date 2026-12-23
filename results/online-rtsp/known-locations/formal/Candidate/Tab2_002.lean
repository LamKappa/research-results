import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_288 : p2_288.accept 2 ⟨⟨61440000000,71680000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_303 : p2_303.accept 2 ⟨⟨61440000000,71680000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_288_316 : f2_288_316.accept 2 ⟨⟨61440000000,71680000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_288 done_p2_303 (by decide +kernel)
theorem done_p2_320 : p2_320.accept 2 ⟨⟨71680000000,81920000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_288_335 : f2_288_335.accept 2 ⟨⟨61440000000,81920000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_288_316 done_p2_320 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
