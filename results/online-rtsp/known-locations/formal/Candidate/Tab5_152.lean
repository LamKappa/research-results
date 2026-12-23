import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_19414 : p5_19414.accept 5 ⟨⟨61440000000,66560000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19429 : p5_19429.accept 5 ⟨⟨61440000000,66560000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19414_19440 : f5_19414_19440.accept 5 ⟨⟨61440000000,66560000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19414 done_p5_19429 (by decide +kernel)
theorem done_p5_19445 : p5_19445.accept 5 ⟨⟨66560000000,71680000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19460 : p5_19460.accept 5 ⟨⟨66560000000,71680000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19445_19471 : f5_19445_19471.accept 5 ⟨⟨66560000000,71680000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19445 done_p5_19460 (by decide +kernel)
theorem done_f5_19414_19471 : f5_19414_19471.accept 5 ⟨⟨61440000000,71680000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19414_19440 done_f5_19445_19471 (by decide +kernel)
theorem done_p5_19477 : p5_19477.accept 5 ⟨⟨61440000000,66560000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19500 : p5_19500.accept 5 ⟨⟨66560000000,71680000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19477_19514 : f5_19477_19514.accept 5 ⟨⟨61440000000,71680000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_19477 done_p5_19500 (by decide +kernel)
theorem done_f5_19414_19514 : f5_19414_19514.accept 5 ⟨⟨61440000000,71680000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_19414_19471 done_f5_19477_19514 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
