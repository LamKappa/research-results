import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_7407 : p3_7407.accept 3 ⟨⟨46080000000,48640000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7426 : p3_7426.accept 3 ⟨⟨48640000000,51200000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7407_7432 : f3_7407_7432.accept 3 ⟨⟨46080000000,51200000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7407 done_p3_7426 (by decide +kernel)
theorem done_p3_7441 : p3_7441.accept 3 ⟨⟨46080000000,47360000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7466 : p3_7466.accept 3 ⟨⟨47360000000,48640000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7441_7481 : f3_7441_7481.accept 3 ⟨⟨46080000000,48640000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7441 done_p3_7466 (by decide +kernel)
theorem done_p3_7485 : p3_7485.accept 3 ⟨⟨46080000000,48640000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7441_7504 : f3_7441_7504.accept 3 ⟨⟨46080000000,48640000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7441_7481 done_p3_7485 (by decide +kernel)
theorem done_p3_7509 : p3_7509.accept 3 ⟨⟨48640000000,51200000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7531 : p3_7531.accept 3 ⟨⟨48640000000,49920000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7546 : p3_7546.accept 3 ⟨⟨49920000000,51200000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7531_7559 : f3_7531_7559.accept 3 ⟨⟨48640000000,51200000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7531 done_p3_7546 (by decide +kernel)
theorem done_f3_7509_7559 : f3_7509_7559.accept 3 ⟨⟨48640000000,51200000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7509 done_f3_7531_7559 (by decide +kernel)
theorem done_f3_7441_7559 : f3_7441_7559.accept 3 ⟨⟨46080000000,51200000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7441_7504 done_f3_7509_7559 (by decide +kernel)
theorem done_f3_7407_7559 : f3_7407_7559.accept 3 ⟨⟨46080000000,51200000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7407_7432 done_f3_7441_7559 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
