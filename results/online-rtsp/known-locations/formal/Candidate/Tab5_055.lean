import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_6811 : p5_6811.accept 5 ⟨⟨25600000000,28160000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6826 : p5_6826.accept 5 ⟨⟨25600000000,28160000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6811_6837 : f5_6811_6837.accept 5 ⟨⟨25600000000,28160000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6811 done_p5_6826 (by decide +kernel)
theorem done_p5_6842 : p5_6842.accept 5 ⟨⟨28160000000,30720000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6857 : p5_6857.accept 5 ⟨⟨28160000000,30720000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6842_6868 : f5_6842_6868.accept 5 ⟨⟨28160000000,30720000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6842 done_p5_6857 (by decide +kernel)
theorem done_f5_6811_6868 : f5_6811_6868.accept 5 ⟨⟨25600000000,30720000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6811_6837 done_f5_6842_6868 (by decide +kernel)
theorem done_p5_6874 : p5_6874.accept 5 ⟨⟨25600000000,28160000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6889 : p5_6889.accept 5 ⟨⟨25600000000,28160000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6874_6900 : f5_6874_6900.accept 5 ⟨⟨25600000000,28160000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6874 done_p5_6889 (by decide +kernel)
theorem done_p5_6905 : p5_6905.accept 5 ⟨⟨28160000000,30720000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6920 : p5_6920.accept 5 ⟨⟨28160000000,30720000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6905_6931 : f5_6905_6931.accept 5 ⟨⟨28160000000,30720000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6905 done_p5_6920 (by decide +kernel)
theorem done_f5_6874_6931 : f5_6874_6931.accept 5 ⟨⟨25600000000,30720000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6874_6900 done_f5_6905_6931 (by decide +kernel)
theorem done_f5_6811_6931 : f5_6811_6931.accept 5 ⟨⟨25600000000,30720000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_6811_6868 done_f5_6874_6931 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
