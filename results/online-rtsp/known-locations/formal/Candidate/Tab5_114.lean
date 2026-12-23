import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_14625 : p5_14625.accept 5 ⟨⟨66560000000,69120000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14640 : p5_14640.accept 5 ⟨⟨66560000000,69120000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14625_14651 : f5_14625_14651.accept 5 ⟨⟨66560000000,69120000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14625 done_p5_14640 (by decide +kernel)
theorem done_p5_14656 : p5_14656.accept 5 ⟨⟨69120000000,71680000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14671 : p5_14671.accept 5 ⟨⟨69120000000,71680000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14656_14682 : f5_14656_14682.accept 5 ⟨⟨69120000000,71680000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14656 done_p5_14671 (by decide +kernel)
theorem done_f5_14625_14682 : f5_14625_14682.accept 5 ⟨⟨66560000000,71680000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14625_14651 done_f5_14656_14682 (by decide +kernel)
theorem done_p5_14688 : p5_14688.accept 5 ⟨⟨66560000000,69120000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14703 : p5_14703.accept 5 ⟨⟨66560000000,69120000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14688_14714 : f5_14688_14714.accept 5 ⟨⟨66560000000,69120000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14688 done_p5_14703 (by decide +kernel)
theorem done_p5_14719 : p5_14719.accept 5 ⟨⟨69120000000,71680000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14734 : p5_14734.accept 5 ⟨⟨69120000000,71680000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14719_14745 : f5_14719_14745.accept 5 ⟨⟨69120000000,71680000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14719 done_p5_14734 (by decide +kernel)
theorem done_f5_14688_14745 : f5_14688_14745.accept 5 ⟨⟨66560000000,71680000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14688_14714 done_f5_14719_14745 (by decide +kernel)
theorem done_f5_14625_14745 : f5_14625_14745.accept 5 ⟨⟨66560000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14625_14682 done_f5_14688_14745 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
