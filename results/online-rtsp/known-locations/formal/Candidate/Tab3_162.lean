import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_20574 : p3_20574.accept 3 ⟨⟨122880000000,128000000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20587 : p3_20587.accept 3 ⟨⟨128000000000,133120000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20574_20606 : f3_20574_20606.accept 3 ⟨⟨122880000000,133120000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20574 done_p3_20587 (by decide +kernel)
theorem done_p3_20610 : p3_20610.accept 3 ⟨⟨122880000000,128000000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20619 : p3_20619.accept 3 ⟨⟨128000000000,133120000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20610_20635 : f3_20610_20635.accept 3 ⟨⟨122880000000,133120000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20610 done_p3_20619 (by decide +kernel)
theorem done_f3_20574_20635 : f3_20574_20635.accept 3 ⟨⟨122880000000,133120000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20574_20606 done_f3_20610_20635 (by decide +kernel)
theorem done_p3_20641 : p3_20641.accept 3 ⟨⟨133120000000,138240000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20657 : p3_20657.accept 3 ⟨⟨138240000000,143360000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20641_20667 : f3_20641_20667.accept 3 ⟨⟨133120000000,143360000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20641 done_p3_20657 (by decide +kernel)
theorem done_p3_20671 : p3_20671.accept 3 ⟨⟨133120000000,143360000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20641_20688 : f3_20641_20688.accept 3 ⟨⟨133120000000,143360000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20641_20667 done_p3_20671 (by decide +kernel)
theorem done_f3_20574_20688 : f3_20574_20688.accept 3 ⟨⟨122880000000,143360000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20574_20635 done_f3_20641_20688 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
