import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_2599 : p2_2599.accept 2 ⟨⟨61440000000,66560000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2614 : p2_2614.accept 2 ⟨⟨61440000000,66560000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2599_2623 : f2_2599_2623.accept 2 ⟨⟨61440000000,66560000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2599 done_p2_2614 (by decide +kernel)
theorem done_p2_2628 : p2_2628.accept 2 ⟨⟨66560000000,71680000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2649 : p2_2649.accept 2 ⟨⟨66560000000,71680000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2628_2662 : f2_2628_2662.accept 2 ⟨⟨66560000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2628 done_p2_2649 (by decide +kernel)
theorem done_f2_2599_2662 : f2_2599_2662.accept 2 ⟨⟨61440000000,71680000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2599_2623 done_f2_2628_2662 (by decide +kernel)
theorem done_p2_2667 : p2_2667.accept 2 ⟨⟨61440000000,66560000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2681 : p2_2681.accept 2 ⟨⟨61440000000,66560000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2667_2692 : f2_2667_2692.accept 2 ⟨⟨61440000000,66560000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2667 done_p2_2681 (by decide +kernel)
theorem done_p2_2697 : p2_2697.accept 2 ⟨⟨66560000000,71680000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2714 : p2_2714.accept 2 ⟨⟨66560000000,71680000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2697_2727 : f2_2697_2727.accept 2 ⟨⟨66560000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2697 done_p2_2714 (by decide +kernel)
theorem done_f2_2667_2727 : f2_2667_2727.accept 2 ⟨⟨61440000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2667_2692 done_f2_2697_2727 (by decide +kernel)
theorem done_f2_2599_2727 : f2_2599_2727.accept 2 ⟨⟨61440000000,71680000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2599_2662 done_f2_2667_2727 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
