import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_15386 : p5_15386.accept 5 ⟨⟨61440000000,64000000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15401 : p5_15401.accept 5 ⟨⟨64000000000,66560000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15386_15414 : f5_15386_15414.accept 5 ⟨⟨61440000000,66560000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_15386 done_p5_15401 (by decide +kernel)
theorem done_p5_15419 : p5_15419.accept 5 ⟨⟨61440000000,66560000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15386_15437 : f5_15386_15437.accept 5 ⟨⟨61440000000,66560000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_15386_15414 done_p5_15419 (by decide +kernel)
theorem done_p5_15444 : p5_15444.accept 5 ⟨⟨66560000000,69120000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15469 : p5_15469.accept 5 ⟨⟨69120000000,71680000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15444_15491 : f5_15444_15491.accept 5 ⟨⟨66560000000,71680000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_15444 done_p5_15469 (by decide +kernel)
theorem done_p5_15496 : p5_15496.accept 5 ⟨⟨66560000000,69120000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15509 : p5_15509.accept 5 ⟨⟨69120000000,71680000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15496_15520 : f5_15496_15520.accept 5 ⟨⟨66560000000,71680000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_15496 done_p5_15509 (by decide +kernel)
theorem done_f5_15444_15520 : f5_15444_15520.accept 5 ⟨⟨66560000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_15444_15491 done_f5_15496_15520 (by decide +kernel)
theorem done_f5_15386_15520 : f5_15386_15520.accept 5 ⟨⟨61440000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15386_15437 done_f5_15444_15520 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
