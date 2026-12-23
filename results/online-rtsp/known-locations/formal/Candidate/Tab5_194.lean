import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_24550 : p5_24550.accept 5 ⟨⟨122880000000,128000000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24565 : p5_24565.accept 5 ⟨⟨122880000000,128000000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24550_24576 : f5_24550_24576.accept 5 ⟨⟨122880000000,128000000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24550 done_p5_24565 (by decide +kernel)
theorem done_p5_24581 : p5_24581.accept 5 ⟨⟨128000000000,133120000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24550_24595 : f5_24550_24595.accept 5 ⟨⟨122880000000,133120000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24550_24576 done_p5_24581 (by decide +kernel)
theorem done_p5_24601 : p5_24601.accept 5 ⟨⟨122880000000,128000000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24616 : p5_24616.accept 5 ⟨⟨122880000000,128000000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24601_24627 : f5_24601_24627.accept 5 ⟨⟨122880000000,128000000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24601 done_p5_24616 (by decide +kernel)
theorem done_p5_24632 : p5_24632.accept 5 ⟨⟨128000000000,133120000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24647 : p5_24647.accept 5 ⟨⟨128000000000,133120000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24632_24658 : f5_24632_24658.accept 5 ⟨⟨128000000000,133120000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24632 done_p5_24647 (by decide +kernel)
theorem done_f5_24601_24658 : f5_24601_24658.accept 5 ⟨⟨122880000000,133120000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24601_24627 done_f5_24632_24658 (by decide +kernel)
theorem done_f5_24550_24658 : f5_24550_24658.accept 5 ⟨⟨122880000000,133120000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_24550_24595 done_f5_24601_24658 (by decide +kernel)
theorem done_p5_24661 : p5_24661.accept 5 ⟨⟨133120000000,143360000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24550_24669 : f5_24550_24669.accept 5 ⟨⟨122880000000,143360000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24550_24658 done_p5_24661 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
