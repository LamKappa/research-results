import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_2176 : p1_2176.accept 1 ⟨⟨10240000000,15360000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2191 : p1_2191.accept 1 ⟨⟨10240000000,15360000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2176_2202 : f1_2176_2202.accept 1 ⟨⟨10240000000,15360000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2176 done_p1_2191 (by decide +kernel)
theorem done_p1_2207 : p1_2207.accept 1 ⟨⟨15360000000,20480000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2222 : p1_2222.accept 1 ⟨⟨15360000000,20480000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2207_2233 : f1_2207_2233.accept 1 ⟨⟨15360000000,20480000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2207 done_p1_2222 (by decide +kernel)
theorem done_f1_2176_2233 : f1_2176_2233.accept 1 ⟨⟨10240000000,20480000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2176_2202 done_f1_2207_2233 (by decide +kernel)
theorem done_p1_2239 : p1_2239.accept 1 ⟨⟨10240000000,15360000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2254 : p1_2254.accept 1 ⟨⟨10240000000,15360000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2239_2265 : f1_2239_2265.accept 1 ⟨⟨10240000000,15360000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2239 done_p1_2254 (by decide +kernel)
theorem done_p1_2270 : p1_2270.accept 1 ⟨⟨15360000000,20480000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2239_2284 : f1_2239_2284.accept 1 ⟨⟨10240000000,20480000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2239_2265 done_p1_2270 (by decide +kernel)
theorem done_f1_2176_2284 : f1_2176_2284.accept 1 ⟨⟨10240000000,20480000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2176_2233 done_f1_2239_2284 (by decide +kernel)
theorem done_p1_2291 : p1_2291.accept 1 ⟨⟨10240000000,15360000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2306 : p1_2306.accept 1 ⟨⟨10240000000,15360000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2291_2317 : f1_2291_2317.accept 1 ⟨⟨10240000000,15360000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2291 done_p1_2306 (by decide +kernel)
theorem done_p1_2320 : p1_2320.accept 1 ⟨⟨15360000000,20480000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2291_2324 : f1_2291_2324.accept 1 ⟨⟨10240000000,20480000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_2291_2317 done_p1_2320 (by decide +kernel)
theorem done_p1_2330 : p1_2330.accept 1 ⟨⟨10240000000,15360000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2351 : p1_2351.accept 1 ⟨⟨15360000000,20480000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2330_2355 : f1_2330_2355.accept 1 ⟨⟨10240000000,20480000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_2330 done_p1_2351 (by decide +kernel)
theorem done_f1_2291_2355 : f1_2291_2355.accept 1 ⟨⟨10240000000,20480000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2291_2324 done_f1_2330_2355 (by decide +kernel)
theorem done_f1_2176_2355 : f1_2176_2355.accept 1 ⟨⟨10240000000,20480000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2176_2284 done_f1_2291_2355 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
