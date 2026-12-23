import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_944 : p5_944.accept 5 ⟨⟨15360000000,17920000000⟩,⟨0,1280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_959 : p5_959.accept 5 ⟨⟨15360000000,17920000000⟩,⟨1280000000,2560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_944_970 : f5_944_970.accept 5 ⟨⟨15360000000,17920000000⟩,⟨0,2560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_944 done_p5_959 (by decide +kernel)
theorem done_p5_974 : p5_974.accept 5 ⟨⟨17920000000,20480000000⟩,⟨0,2560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_944_987 : f5_944_987.accept 5 ⟨⟨15360000000,20480000000⟩,⟨0,2560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_944_970 done_p5_974 (by decide +kernel)
theorem done_p5_993 : p5_993.accept 5 ⟨⟨15360000000,17920000000⟩,⟨2560000000,3840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1008 : p5_1008.accept 5 ⟨⟨15360000000,17920000000⟩,⟨3840000000,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_993_1019 : f5_993_1019.accept 5 ⟨⟨15360000000,17920000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_993 done_p5_1008 (by decide +kernel)
theorem done_p5_1024 : p5_1024.accept 5 ⟨⟨17920000000,20480000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_993_1032 : f5_993_1032.accept 5 ⟨⟨15360000000,20480000000⟩,⟨2560000000,5120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_993_1019 done_p5_1024 (by decide +kernel)
theorem done_f5_944_1032 : f5_944_1032.accept 5 ⟨⟨15360000000,20480000000⟩,⟨0,5120000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_944_987 done_f5_993_1032 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
