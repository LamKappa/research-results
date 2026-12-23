import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_10330 : p3_10330.accept 3 ⟨⟨61440000000,66560000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10355 : p3_10355.accept 3 ⟨⟨61440000000,64000000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10372 : p3_10372.accept 3 ⟨⟨64000000000,66560000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10355_10383 : f3_10355_10383.accept 3 ⟨⟨61440000000,66560000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10355 done_p3_10372 (by decide +kernel)
theorem done_f3_10330_10383 : f3_10330_10383.accept 3 ⟨⟨61440000000,66560000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10330 done_f3_10355_10383 (by decide +kernel)
theorem done_p3_10388 : p3_10388.accept 3 ⟨⟨66560000000,71680000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10416 : p3_10416.accept 3 ⟨⟨66560000000,69120000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10428 : p3_10428.accept 3 ⟨⟨69120000000,71680000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10416_10440 : f3_10416_10440.accept 3 ⟨⟨66560000000,71680000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10416 done_p3_10428 (by decide +kernel)
theorem done_f3_10388_10440 : f3_10388_10440.accept 3 ⟨⟨66560000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10388 done_f3_10416_10440 (by decide +kernel)
theorem done_f3_10330_10440 : f3_10330_10440.accept 3 ⟨⟨61440000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10330_10383 done_f3_10388_10440 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
