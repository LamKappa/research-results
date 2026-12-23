import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_8797 : p1_8797.accept 1 ⟨⟨61440000000,64000000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8814 : p1_8814.accept 1 ⟨⟨64000000000,66560000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8797_8829 : f1_8797_8829.accept 1 ⟨⟨61440000000,66560000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8797 done_p1_8814 (by decide +kernel)
theorem done_p1_8834 : p1_8834.accept 1 ⟨⟨61440000000,66560000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8797_8850 : f1_8797_8850.accept 1 ⟨⟨61440000000,66560000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8797_8829 done_p1_8834 (by decide +kernel)
theorem done_p1_8857 : p1_8857.accept 1 ⟨⟨66560000000,69120000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8880 : p1_8880.accept 1 ⟨⟨69120000000,71680000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8898 : p1_8898.accept 1 ⟨⟨69120000000,71680000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8880_8904 : f1_8880_8904.accept 1 ⟨⟨69120000000,71680000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8880 done_p1_8898 (by decide +kernel)
theorem done_f1_8857_8904 : f1_8857_8904.accept 1 ⟨⟨66560000000,71680000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8857 done_f1_8880_8904 (by decide +kernel)
theorem done_p1_8909 : p1_8909.accept 1 ⟨⟨66560000000,69120000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8918 : p1_8918.accept 1 ⟨⟨69120000000,71680000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8909_8933 : f1_8909_8933.accept 1 ⟨⟨66560000000,71680000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8909 done_p1_8918 (by decide +kernel)
theorem done_f1_8857_8933 : f1_8857_8933.accept 1 ⟨⟨66560000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8857_8904 done_f1_8909_8933 (by decide +kernel)
theorem done_f1_8797_8933 : f1_8797_8933.accept 1 ⟨⟨61440000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8797_8850 done_f1_8857_8933 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
