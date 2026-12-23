import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_14230 : p4_14230.accept 4 ⟨⟨81920000000,84480000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14247 : p4_14247.accept 4 ⟨⟨84480000000,87040000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14230_14262 : f4_14230_14262.accept 4 ⟨⟨81920000000,87040000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14230 done_p4_14247 (by decide +kernel)
theorem done_p4_14268 : p4_14268.accept 4 ⟨⟨81920000000,84480000000⟩,⟨148480000000,151040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14283 : p4_14283.accept 4 ⟨⟨81920000000,84480000000⟩,⟨151040000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14268_14292 : f4_14268_14292.accept 4 ⟨⟨81920000000,84480000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14268 done_p4_14283 (by decide +kernel)
theorem done_p4_14296 : p4_14296.accept 4 ⟨⟨84480000000,87040000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14268_14313 : f4_14268_14313.accept 4 ⟨⟨81920000000,87040000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14268_14292 done_p4_14296 (by decide +kernel)
theorem done_f4_14230_14313 : f4_14230_14313.accept 4 ⟨⟨81920000000,87040000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14230_14262 done_f4_14268_14313 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
