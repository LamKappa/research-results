import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_12811 : p5_12811.accept 5 ⟨⟨66560000000,69120000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12825 : p5_12825.accept 5 ⟨⟨66560000000,69120000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12811_12836 : f5_12811_12836.accept 5 ⟨⟨66560000000,69120000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12811 done_p5_12825 (by decide +kernel)
theorem done_p5_12841 : p5_12841.accept 5 ⟨⟨69120000000,71680000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12856 : p5_12856.accept 5 ⟨⟨69120000000,71680000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12841_12867 : f5_12841_12867.accept 5 ⟨⟨69120000000,71680000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12841 done_p5_12856 (by decide +kernel)
theorem done_f5_12811_12867 : f5_12811_12867.accept 5 ⟨⟨66560000000,71680000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12811_12836 done_f5_12841_12867 (by decide +kernel)
theorem done_p5_12873 : p5_12873.accept 5 ⟨⟨66560000000,69120000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12888 : p5_12888.accept 5 ⟨⟨66560000000,69120000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12873_12899 : f5_12873_12899.accept 5 ⟨⟨66560000000,69120000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12873 done_p5_12888 (by decide +kernel)
theorem done_p5_12904 : p5_12904.accept 5 ⟨⟨69120000000,71680000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12919 : p5_12919.accept 5 ⟨⟨69120000000,71680000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12904_12930 : f5_12904_12930.accept 5 ⟨⟨69120000000,71680000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12904 done_p5_12919 (by decide +kernel)
theorem done_f5_12873_12930 : f5_12873_12930.accept 5 ⟨⟨66560000000,71680000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12873_12899 done_f5_12904_12930 (by decide +kernel)
theorem done_f5_12811_12930 : f5_12811_12930.accept 5 ⟨⟨66560000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_12811_12867 done_f5_12873_12930 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
