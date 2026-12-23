import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_12431 : p1_12431.accept 1 ⟨⟨81920000000,84480000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12444 : p1_12444.accept 1 ⟨⟨84480000000,87040000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12431_12455 : f1_12431_12455.accept 1 ⟨⟨81920000000,87040000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12431 done_p1_12444 (by decide +kernel)
theorem done_p1_12459 : p1_12459.accept 1 ⟨⟨81920000000,87040000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12431_12472 : f1_12431_12472.accept 1 ⟨⟨81920000000,87040000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12431_12455 done_p1_12459 (by decide +kernel)
theorem done_p1_12478 : p1_12478.accept 1 ⟨⟨87040000000,89600000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12493 : p1_12493.accept 1 ⟨⟨89600000000,92160000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12478_12502 : f1_12478_12502.accept 1 ⟨⟨87040000000,92160000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12478 done_p1_12493 (by decide +kernel)
theorem done_p1_12507 : p1_12507.accept 1 ⟨⟨87040000000,89600000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12520 : p1_12520.accept 1 ⟨⟨89600000000,92160000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12507_12531 : f1_12507_12531.accept 1 ⟨⟨87040000000,92160000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12507 done_p1_12520 (by decide +kernel)
theorem done_f1_12478_12531 : f1_12478_12531.accept 1 ⟨⟨87040000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12478_12502 done_f1_12507_12531 (by decide +kernel)
theorem done_f1_12431_12531 : f1_12431_12531.accept 1 ⟨⟨81920000000,92160000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12431_12472 done_f1_12478_12531 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
