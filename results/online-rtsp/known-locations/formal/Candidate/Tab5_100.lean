import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_12700 : p5_12700.accept 5 ⟨⟨61440000000,64000000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12723 : p5_12723.accept 5 ⟨⟨64000000000,66560000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12700_12742 : f5_12700_12742.accept 5 ⟨⟨61440000000,66560000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_12700 done_p5_12723 (by decide +kernel)
theorem done_p5_12748 : p5_12748.accept 5 ⟨⟨61440000000,64000000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12763 : p5_12763.accept 5 ⟨⟨61440000000,64000000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12748_12774 : f5_12748_12774.accept 5 ⟨⟨61440000000,64000000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12748 done_p5_12763 (by decide +kernel)
theorem done_p5_12779 : p5_12779.accept 5 ⟨⟨64000000000,66560000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12794 : p5_12794.accept 5 ⟨⟨64000000000,66560000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12779_12805 : f5_12779_12805.accept 5 ⟨⟨64000000000,66560000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12779 done_p5_12794 (by decide +kernel)
theorem done_f5_12748_12805 : f5_12748_12805.accept 5 ⟨⟨61440000000,66560000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12748_12774 done_f5_12779_12805 (by decide +kernel)
theorem done_f5_12700_12805 : f5_12700_12805.accept 5 ⟨⟨61440000000,66560000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_12700_12742 done_f5_12748_12805 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
