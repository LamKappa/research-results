import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_9709 : p5_9709.accept 5 ⟨⟨20480000000,25600000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9724 : p5_9724.accept 5 ⟨⟨20480000000,25600000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9709_9735 : f5_9709_9735.accept 5 ⟨⟨20480000000,25600000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9709 done_p5_9724 (by decide +kernel)
theorem done_p5_9740 : p5_9740.accept 5 ⟨⟨25600000000,30720000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9755 : p5_9755.accept 5 ⟨⟨25600000000,30720000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9740_9766 : f5_9740_9766.accept 5 ⟨⟨25600000000,30720000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9740 done_p5_9755 (by decide +kernel)
theorem done_f5_9709_9766 : f5_9709_9766.accept 5 ⟨⟨20480000000,30720000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9709_9735 done_f5_9740_9766 (by decide +kernel)
theorem done_p5_9772 : p5_9772.accept 5 ⟨⟨20480000000,25600000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9787 : p5_9787.accept 5 ⟨⟨20480000000,25600000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9772_9798 : f5_9772_9798.accept 5 ⟨⟨20480000000,25600000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9772 done_p5_9787 (by decide +kernel)
theorem done_p5_9803 : p5_9803.accept 5 ⟨⟨25600000000,30720000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9818 : p5_9818.accept 5 ⟨⟨25600000000,30720000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9803_9829 : f5_9803_9829.accept 5 ⟨⟨25600000000,30720000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9803 done_p5_9818 (by decide +kernel)
theorem done_f5_9772_9829 : f5_9772_9829.accept 5 ⟨⟨20480000000,30720000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9772_9798 done_f5_9803_9829 (by decide +kernel)
theorem done_f5_9709_9829 : f5_9709_9829.accept 5 ⟨⟨20480000000,30720000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_9709_9766 done_f5_9772_9829 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
