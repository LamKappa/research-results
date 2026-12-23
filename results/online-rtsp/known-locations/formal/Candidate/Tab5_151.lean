import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_19286 : p5_19286.accept 5 ⟨⟨71680000000,76800000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19301 : p5_19301.accept 5 ⟨⟨71680000000,76800000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19286_19312 : f5_19286_19312.accept 5 ⟨⟨71680000000,76800000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19286 done_p5_19301 (by decide +kernel)
theorem done_p5_19317 : p5_19317.accept 5 ⟨⟨76800000000,81920000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19332 : p5_19332.accept 5 ⟨⟨76800000000,81920000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19317_19343 : f5_19317_19343.accept 5 ⟨⟨76800000000,81920000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19317 done_p5_19332 (by decide +kernel)
theorem done_f5_19286_19343 : f5_19286_19343.accept 5 ⟨⟨71680000000,81920000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19286_19312 done_f5_19317_19343 (by decide +kernel)
theorem done_p5_19349 : p5_19349.accept 5 ⟨⟨71680000000,76800000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19364 : p5_19364.accept 5 ⟨⟨71680000000,76800000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19349_19375 : f5_19349_19375.accept 5 ⟨⟨71680000000,76800000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19349 done_p5_19364 (by decide +kernel)
theorem done_p5_19380 : p5_19380.accept 5 ⟨⟨76800000000,81920000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19395 : p5_19395.accept 5 ⟨⟨76800000000,81920000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19380_19406 : f5_19380_19406.accept 5 ⟨⟨76800000000,81920000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19380 done_p5_19395 (by decide +kernel)
theorem done_f5_19349_19406 : f5_19349_19406.accept 5 ⟨⟨71680000000,81920000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19349_19375 done_f5_19380_19406 (by decide +kernel)
theorem done_f5_19286_19406 : f5_19286_19406.accept 5 ⟨⟨71680000000,81920000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_19286_19343 done_f5_19349_19406 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
