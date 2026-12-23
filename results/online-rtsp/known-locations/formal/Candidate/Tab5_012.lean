import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_1571 : p5_1571.accept 5 ⟨⟨10240000000,12800000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1596 : p5_1596.accept 5 ⟨⟨12800000000,15360000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1611 : p5_1611.accept 5 ⟨⟨12800000000,15360000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1596_1622 : f5_1596_1622.accept 5 ⟨⟨12800000000,15360000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1596 done_p5_1611 (by decide +kernel)
theorem done_f5_1571_1622 : f5_1571_1622.accept 5 ⟨⟨10240000000,15360000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_1571 done_f5_1596_1622 (by decide +kernel)
theorem done_p5_1627 : p5_1627.accept 5 ⟨⟨10240000000,12800000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1649 : p5_1649.accept 5 ⟨⟨12800000000,15360000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1664 : p5_1664.accept 5 ⟨⟨12800000000,15360000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1649_1675 : f5_1649_1675.accept 5 ⟨⟨12800000000,15360000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1649 done_p5_1664 (by decide +kernel)
theorem done_f5_1627_1675 : f5_1627_1675.accept 5 ⟨⟨10240000000,15360000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_1627 done_f5_1649_1675 (by decide +kernel)
theorem done_f5_1571_1675 : f5_1571_1675.accept 5 ⟨⟨10240000000,15360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_1571_1622 done_f5_1627_1675 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
