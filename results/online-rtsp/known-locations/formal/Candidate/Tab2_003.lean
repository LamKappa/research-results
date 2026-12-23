import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_342 : p2_342.accept 2 ⟨⟨61440000000,64000000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_357 : p2_357.accept 2 ⟨⟨64000000000,66560000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_342_369 : f2_342_369.accept 2 ⟨⟨61440000000,66560000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_342 done_p2_357 (by decide +kernel)
theorem done_p2_376 : p2_376.accept 2 ⟨⟨61440000000,64000000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_401 : p2_401.accept 2 ⟨⟨64000000000,66560000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_376_416 : f2_376_416.accept 2 ⟨⟨61440000000,66560000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_376 done_p2_401 (by decide +kernel)
theorem done_f2_342_416 : f2_342_416.accept 2 ⟨⟨61440000000,66560000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_342_369 done_f2_376_416 (by decide +kernel)
theorem done_p2_421 : p2_421.accept 2 ⟨⟨66560000000,71680000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_440 : p2_440.accept 2 ⟨⟨66560000000,69120000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_462 : p2_462.accept 2 ⟨⟨66560000000,69120000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_440_480 : f2_440_480.accept 2 ⟨⟨66560000000,69120000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_440 done_p2_462 (by decide +kernel)
theorem done_p2_484 : p2_484.accept 2 ⟨⟨69120000000,71680000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_440_497 : f2_440_497.accept 2 ⟨⟨66560000000,71680000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_440_480 done_p2_484 (by decide +kernel)
theorem done_f2_421_497 : f2_421_497.accept 2 ⟨⟨66560000000,71680000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_421 done_f2_440_497 (by decide +kernel)
theorem done_f2_342_497 : f2_342_497.accept 2 ⟨⟨61440000000,71680000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_342_416 done_f2_421_497 (by decide +kernel)
theorem done_p2_502 : p2_502.accept 2 ⟨⟨71680000000,81920000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_342_522 : f2_342_522.accept 2 ⟨⟨61440000000,81920000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_342_497 done_p2_502 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
