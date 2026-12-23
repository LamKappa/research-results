import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_18173 : p5_18173.accept 5 ⟨⟨51200000000,56320000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18201 : p5_18201.accept 5 ⟨⟨56320000000,61440000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18216 : p5_18216.accept 5 ⟨⟨56320000000,61440000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18201_18227 : f5_18201_18227.accept 5 ⟨⟨56320000000,61440000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18201 done_p5_18216 (by decide +kernel)
theorem done_f5_18173_18227 : f5_18173_18227.accept 5 ⟨⟨51200000000,61440000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_18173 done_f5_18201_18227 (by decide +kernel)
theorem done_p5_18233 : p5_18233.accept 5 ⟨⟨51200000000,56320000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18248 : p5_18248.accept 5 ⟨⟨51200000000,56320000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18233_18259 : f5_18233_18259.accept 5 ⟨⟨51200000000,56320000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18233 done_p5_18248 (by decide +kernel)
theorem done_p5_18264 : p5_18264.accept 5 ⟨⟨56320000000,61440000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18279 : p5_18279.accept 5 ⟨⟨56320000000,61440000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18264_18290 : f5_18264_18290.accept 5 ⟨⟨56320000000,61440000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18264 done_p5_18279 (by decide +kernel)
theorem done_f5_18233_18290 : f5_18233_18290.accept 5 ⟨⟨51200000000,61440000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18233_18259 done_f5_18264_18290 (by decide +kernel)
theorem done_f5_18173_18290 : f5_18173_18290.accept 5 ⟨⟨51200000000,61440000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_18173_18227 done_f5_18233_18290 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
