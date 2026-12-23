import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_6539 : p0_6539.accept 0 ⟨⟨61440000000,66560000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6556 : p0_6556.accept 0 ⟨⟨61440000000,66560000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6539_6567 : f0_6539_6567.accept 0 ⟨⟨61440000000,66560000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6539 done_p0_6556 (by decide +kernel)
theorem done_p0_6572 : p0_6572.accept 0 ⟨⟨66560000000,71680000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6587 : p0_6587.accept 0 ⟨⟨66560000000,71680000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6572_6598 : f0_6572_6598.accept 0 ⟨⟨66560000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6572 done_p0_6587 (by decide +kernel)
theorem done_f0_6539_6598 : f0_6539_6598.accept 0 ⟨⟨61440000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6539_6567 done_f0_6572_6598 (by decide +kernel)
theorem done_p0_6604 : p0_6604.accept 0 ⟨⟨61440000000,66560000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6619 : p0_6619.accept 0 ⟨⟨61440000000,66560000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6604_6630 : f0_6604_6630.accept 0 ⟨⟨61440000000,66560000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6604 done_p0_6619 (by decide +kernel)
theorem done_p0_6635 : p0_6635.accept 0 ⟨⟨66560000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6604_6657 : f0_6604_6657.accept 0 ⟨⟨61440000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6604_6630 done_p0_6635 (by decide +kernel)
theorem done_f0_6539_6657 : f0_6539_6657.accept 0 ⟨⟨61440000000,71680000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6539_6598 done_f0_6604_6657 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
