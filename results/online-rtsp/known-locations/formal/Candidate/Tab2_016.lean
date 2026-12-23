import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_1919 : p2_1919.accept 2 ⟨⟨71680000000,76800000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1937 : p2_1937.accept 2 ⟨⟨71680000000,76800000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1919_1957 : f2_1919_1957.accept 2 ⟨⟨71680000000,76800000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1919 done_p2_1937 (by decide +kernel)
theorem done_p2_1962 : p2_1962.accept 2 ⟨⟨76800000000,81920000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1983 : p2_1983.accept 2 ⟨⟨76800000000,81920000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1962_2000 : f2_1962_2000.accept 2 ⟨⟨76800000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1962 done_p2_1983 (by decide +kernel)
theorem done_f2_1919_2000 : f2_1919_2000.accept 2 ⟨⟨71680000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1919_1957 done_f2_1962_2000 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
