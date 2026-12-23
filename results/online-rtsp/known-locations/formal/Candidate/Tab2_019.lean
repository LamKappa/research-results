import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_2243 : p2_2243.accept 2 ⟨⟨71680000000,74240000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2256 : p2_2256.accept 2 ⟨⟨74240000000,76800000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2243_2267 : f2_2243_2267.accept 2 ⟨⟨71680000000,76800000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2243 done_p2_2256 (by decide +kernel)
theorem done_p2_2271 : p2_2271.accept 2 ⟨⟨71680000000,76800000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2243_2292 : f2_2243_2292.accept 2 ⟨⟨71680000000,76800000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2243_2267 done_p2_2271 (by decide +kernel)
theorem done_p2_2298 : p2_2298.accept 2 ⟨⟨76800000000,79360000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2313 : p2_2313.accept 2 ⟨⟨79360000000,81920000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2298_2324 : f2_2298_2324.accept 2 ⟨⟨76800000000,81920000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2298 done_p2_2313 (by decide +kernel)
theorem done_p2_2329 : p2_2329.accept 2 ⟨⟨76800000000,79360000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2344 : p2_2344.accept 2 ⟨⟨79360000000,81920000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2329_2359 : f2_2329_2359.accept 2 ⟨⟨76800000000,81920000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2329 done_p2_2344 (by decide +kernel)
theorem done_f2_2298_2359 : f2_2298_2359.accept 2 ⟨⟨76800000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2298_2324 done_f2_2329_2359 (by decide +kernel)
theorem done_f2_2243_2359 : f2_2243_2359.accept 2 ⟨⟨71680000000,81920000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2243_2292 done_f2_2298_2359 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
