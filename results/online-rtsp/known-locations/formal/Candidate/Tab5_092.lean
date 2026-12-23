import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_11568 : p5_11568.accept 5 ⟨⟨40960000000,43520000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11583 : p5_11583.accept 5 ⟨⟨40960000000,43520000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11568_11594 : f5_11568_11594.accept 5 ⟨⟨40960000000,43520000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11568 done_p5_11583 (by decide +kernel)
theorem done_p5_11599 : p5_11599.accept 5 ⟨⟨43520000000,46080000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11614 : p5_11614.accept 5 ⟨⟨43520000000,46080000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11599_11625 : f5_11599_11625.accept 5 ⟨⟨43520000000,46080000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11599 done_p5_11614 (by decide +kernel)
theorem done_f5_11568_11625 : f5_11568_11625.accept 5 ⟨⟨40960000000,46080000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11568_11594 done_f5_11599_11625 (by decide +kernel)
theorem done_p5_11631 : p5_11631.accept 5 ⟨⟨40960000000,43520000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11646 : p5_11646.accept 5 ⟨⟨40960000000,43520000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11631_11657 : f5_11631_11657.accept 5 ⟨⟨40960000000,43520000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11631 done_p5_11646 (by decide +kernel)
theorem done_p5_11662 : p5_11662.accept 5 ⟨⟨43520000000,46080000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11677 : p5_11677.accept 5 ⟨⟨43520000000,46080000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11662_11688 : f5_11662_11688.accept 5 ⟨⟨43520000000,46080000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11662 done_p5_11677 (by decide +kernel)
theorem done_f5_11631_11688 : f5_11631_11688.accept 5 ⟨⟨40960000000,46080000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11631_11657 done_f5_11662_11688 (by decide +kernel)
theorem done_f5_11568_11688 : f5_11568_11688.accept 5 ⟨⟨40960000000,46080000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_11568_11625 done_f5_11631_11688 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
