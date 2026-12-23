import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_20858 : p5_20858.accept 5 ⟨⟨81920000000,87040000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20873 : p5_20873.accept 5 ⟨⟨81920000000,87040000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20858_20884 : f5_20858_20884.accept 5 ⟨⟨81920000000,87040000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20858 done_p5_20873 (by decide +kernel)
theorem done_p5_20889 : p5_20889.accept 5 ⟨⟨87040000000,92160000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20904 : p5_20904.accept 5 ⟨⟨87040000000,92160000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20889_20915 : f5_20889_20915.accept 5 ⟨⟨87040000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20889 done_p5_20904 (by decide +kernel)
theorem done_f5_20858_20915 : f5_20858_20915.accept 5 ⟨⟨81920000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20858_20884 done_f5_20889_20915 (by decide +kernel)
theorem done_p5_20921 : p5_20921.accept 5 ⟨⟨81920000000,87040000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20936 : p5_20936.accept 5 ⟨⟨81920000000,87040000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20921_20947 : f5_20921_20947.accept 5 ⟨⟨81920000000,87040000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20921 done_p5_20936 (by decide +kernel)
theorem done_p5_20952 : p5_20952.accept 5 ⟨⟨87040000000,92160000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20967 : p5_20967.accept 5 ⟨⟨87040000000,92160000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20952_20978 : f5_20952_20978.accept 5 ⟨⟨87040000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20952 done_p5_20967 (by decide +kernel)
theorem done_f5_20921_20978 : f5_20921_20978.accept 5 ⟨⟨81920000000,92160000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20921_20947 done_f5_20952_20978 (by decide +kernel)
theorem done_f5_20858_20978 : f5_20858_20978.accept 5 ⟨⟨81920000000,92160000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_20858_20915 done_f5_20921_20978 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
