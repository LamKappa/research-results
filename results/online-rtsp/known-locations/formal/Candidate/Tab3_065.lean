import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_8267 : p3_8267.accept 3 ⟨⟨61440000000,66560000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8294 : p3_8294.accept 3 ⟨⟨61440000000,64000000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8306 : p3_8306.accept 3 ⟨⟨64000000000,66560000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8294_8319 : f3_8294_8319.accept 3 ⟨⟨61440000000,66560000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8294 done_p3_8306 (by decide +kernel)
theorem done_f3_8267_8319 : f3_8267_8319.accept 3 ⟨⟨61440000000,66560000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8267 done_f3_8294_8319 (by decide +kernel)
theorem done_p3_8324 : p3_8324.accept 3 ⟨⟨66560000000,71680000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8341 : p3_8341.accept 3 ⟨⟨66560000000,69120000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8352 : p3_8352.accept 3 ⟨⟨69120000000,71680000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8341_8366 : f3_8341_8366.accept 3 ⟨⟨66560000000,71680000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8341 done_p3_8352 (by decide +kernel)
theorem done_f3_8324_8366 : f3_8324_8366.accept 3 ⟨⟨66560000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8324 done_f3_8341_8366 (by decide +kernel)
theorem done_f3_8267_8366 : f3_8267_8366.accept 3 ⟨⟨61440000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8267_8319 done_f3_8324_8366 (by decide +kernel)
theorem done_p3_8371 : p3_8371.accept 3 ⟨⟨61440000000,66560000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8396 : p3_8396.accept 3 ⟨⟨66560000000,69120000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8408 : p3_8408.accept 3 ⟨⟨66560000000,69120000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8396_8421 : f3_8396_8421.accept 3 ⟨⟨66560000000,69120000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8396 done_p3_8408 (by decide +kernel)
theorem done_p3_8424 : p3_8424.accept 3 ⟨⟨69120000000,71680000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8396_8434 : f3_8396_8434.accept 3 ⟨⟨66560000000,71680000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8396_8421 done_p3_8424 (by decide +kernel)
theorem done_p3_8437 : p3_8437.accept 3 ⟨⟨66560000000,71680000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8396_8441 : f3_8396_8441.accept 3 ⟨⟨66560000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_8396_8434 done_p3_8437 (by decide +kernel)
theorem done_f3_8371_8441 : f3_8371_8441.accept 3 ⟨⟨61440000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8371 done_f3_8396_8441 (by decide +kernel)
theorem done_f3_8267_8441 : f3_8267_8441.accept 3 ⟨⟨61440000000,71680000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_8267_8366 done_f3_8371_8441 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
