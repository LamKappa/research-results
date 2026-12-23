import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_20174 : p5_20174.accept 5 ⟨⟨81920000000,87040000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20189 : p5_20189.accept 5 ⟨⟨81920000000,87040000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20174_20200 : f5_20174_20200.accept 5 ⟨⟨81920000000,87040000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20174 done_p5_20189 (by decide +kernel)
theorem done_p5_20205 : p5_20205.accept 5 ⟨⟨87040000000,92160000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20220 : p5_20220.accept 5 ⟨⟨87040000000,92160000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20205_20231 : f5_20205_20231.accept 5 ⟨⟨87040000000,92160000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20205 done_p5_20220 (by decide +kernel)
theorem done_f5_20174_20231 : f5_20174_20231.accept 5 ⟨⟨81920000000,92160000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20174_20200 done_f5_20205_20231 (by decide +kernel)
theorem done_p5_20237 : p5_20237.accept 5 ⟨⟨81920000000,87040000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20252 : p5_20252.accept 5 ⟨⟨81920000000,87040000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20237_20263 : f5_20237_20263.accept 5 ⟨⟨81920000000,87040000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20237 done_p5_20252 (by decide +kernel)
theorem done_p5_20268 : p5_20268.accept 5 ⟨⟨87040000000,92160000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20283 : p5_20283.accept 5 ⟨⟨87040000000,92160000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20268_20294 : f5_20268_20294.accept 5 ⟨⟨87040000000,92160000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20268 done_p5_20283 (by decide +kernel)
theorem done_f5_20237_20294 : f5_20237_20294.accept 5 ⟨⟨81920000000,92160000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20237_20263 done_f5_20268_20294 (by decide +kernel)
theorem done_f5_20174_20294 : f5_20174_20294.accept 5 ⟨⟨81920000000,92160000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_20174_20231 done_f5_20237_20294 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
