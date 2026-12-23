import Candidate.Sheet3_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_21482 : p3_21482.accept 3 ⟨⟨143360000000,163840000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21504 : p3_21504.accept 3 ⟨⟨143360000000,163840000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21482_21518 : f3_21482_21518.accept 3 ⟨⟨143360000000,163840000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21482 done_p3_21504 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
