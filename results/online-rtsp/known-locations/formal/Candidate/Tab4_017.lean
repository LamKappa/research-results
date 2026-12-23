import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_2230 : p4_2230.accept 4 ⟨⟨61440000000,71680000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2257 : p4_2257.accept 4 ⟨⟨61440000000,66560000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2276 : p4_2276.accept 4 ⟨⟨66560000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2257_2282 : f4_2257_2282.accept 4 ⟨⟨61440000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2257 done_p4_2276 (by decide +kernel)
theorem done_f4_2230_2282 : f4_2230_2282.accept 4 ⟨⟨61440000000,71680000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2230 done_f4_2257_2282 (by decide +kernel)
theorem done_p4_2287 : p4_2287.accept 4 ⟨⟨71680000000,81920000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2300 : p4_2300.accept 4 ⟨⟨71680000000,81920000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2287_2311 : f4_2287_2311.accept 4 ⟨⟨71680000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2287 done_p4_2300 (by decide +kernel)
theorem done_f4_2230_2311 : f4_2230_2311.accept 4 ⟨⟨61440000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_2230_2282 done_f4_2287_2311 (by decide +kernel)
theorem done_p4_2318 : p4_2318.accept 4 ⟨⟨61440000000,66560000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2330 : p4_2330.accept 4 ⟨⟨66560000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2318_2346 : f4_2318_2346.accept 4 ⟨⟨61440000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2318 done_p4_2330 (by decide +kernel)
theorem done_p4_2350 : p4_2350.accept 4 ⟨⟨61440000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2318_2365 : f4_2318_2365.accept 4 ⟨⟨61440000000,71680000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2318_2346 done_p4_2350 (by decide +kernel)
theorem done_p4_2370 : p4_2370.accept 4 ⟨⟨71680000000,81920000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2391 : p4_2391.accept 4 ⟨⟨71680000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2370_2406 : f4_2370_2406.accept 4 ⟨⟨71680000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2370 done_p4_2391 (by decide +kernel)
theorem done_f4_2318_2406 : f4_2318_2406.accept 4 ⟨⟨61440000000,81920000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_2318_2365 done_f4_2370_2406 (by decide +kernel)
theorem done_f4_2230_2406 : f4_2230_2406.accept 4 ⟨⟨61440000000,81920000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2230_2311 done_f4_2318_2406 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
