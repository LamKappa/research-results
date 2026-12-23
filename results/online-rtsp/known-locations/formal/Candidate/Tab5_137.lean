import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_17553 : p5_17553.accept 5 ⟨⟨61440000000,66560000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17568 : p5_17568.accept 5 ⟨⟨61440000000,66560000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17553_17579 : f5_17553_17579.accept 5 ⟨⟨61440000000,66560000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17553 done_p5_17568 (by decide +kernel)
theorem done_p5_17584 : p5_17584.accept 5 ⟨⟨66560000000,71680000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17599 : p5_17599.accept 5 ⟨⟨66560000000,71680000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17584_17610 : f5_17584_17610.accept 5 ⟨⟨66560000000,71680000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17584 done_p5_17599 (by decide +kernel)
theorem done_f5_17553_17610 : f5_17553_17610.accept 5 ⟨⟨61440000000,71680000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17553_17579 done_f5_17584_17610 (by decide +kernel)
theorem done_p5_17616 : p5_17616.accept 5 ⟨⟨61440000000,66560000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17631 : p5_17631.accept 5 ⟨⟨61440000000,66560000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17616_17642 : f5_17616_17642.accept 5 ⟨⟨61440000000,66560000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17616 done_p5_17631 (by decide +kernel)
theorem done_p5_17647 : p5_17647.accept 5 ⟨⟨66560000000,71680000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17662 : p5_17662.accept 5 ⟨⟨66560000000,71680000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17647_17673 : f5_17647_17673.accept 5 ⟨⟨66560000000,71680000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17647 done_p5_17662 (by decide +kernel)
theorem done_f5_17616_17673 : f5_17616_17673.accept 5 ⟨⟨61440000000,71680000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17616_17642 done_f5_17647_17673 (by decide +kernel)
theorem done_f5_17553_17673 : f5_17553_17673.accept 5 ⟨⟨61440000000,71680000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17553_17610 done_f5_17616_17673 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
