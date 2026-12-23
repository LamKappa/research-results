import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_20694 : p3_20694.accept 3 ⟨⟨122880000000,133120000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20711 : p3_20711.accept 3 ⟨⟨122880000000,133120000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20694_20724 : f3_20694_20724.accept 3 ⟨⟨122880000000,133120000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20694 done_p3_20711 (by decide +kernel)
theorem done_p3_20730 : p3_20730.accept 3 ⟨⟨133120000000,143360000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20753 : p3_20753.accept 3 ⟨⟨133120000000,138240000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20779 : p3_20779.accept 3 ⟨⟨138240000000,143360000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20753_20785 : f3_20753_20785.accept 3 ⟨⟨133120000000,143360000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20753 done_p3_20779 (by decide +kernel)
theorem done_f3_20730_20785 : f3_20730_20785.accept 3 ⟨⟨133120000000,143360000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20730 done_f3_20753_20785 (by decide +kernel)
theorem done_f3_20694_20785 : f3_20694_20785.accept 3 ⟨⟨122880000000,143360000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20694_20724 done_f3_20730_20785 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
