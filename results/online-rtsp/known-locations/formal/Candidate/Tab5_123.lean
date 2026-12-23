import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_15764 : p5_15764.accept 5 ⟨⟨40960000000,46080000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15779 : p5_15779.accept 5 ⟨⟨40960000000,46080000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15764_15790 : f5_15764_15790.accept 5 ⟨⟨40960000000,46080000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15764 done_p5_15779 (by decide +kernel)
theorem done_p5_15795 : p5_15795.accept 5 ⟨⟨46080000000,51200000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15810 : p5_15810.accept 5 ⟨⟨46080000000,51200000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15795_15821 : f5_15795_15821.accept 5 ⟨⟨46080000000,51200000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15795 done_p5_15810 (by decide +kernel)
theorem done_f5_15764_15821 : f5_15764_15821.accept 5 ⟨⟨40960000000,51200000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15764_15790 done_f5_15795_15821 (by decide +kernel)
theorem done_p5_15827 : p5_15827.accept 5 ⟨⟨40960000000,46080000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15842 : p5_15842.accept 5 ⟨⟨40960000000,46080000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15827_15853 : f5_15827_15853.accept 5 ⟨⟨40960000000,46080000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15827 done_p5_15842 (by decide +kernel)
theorem done_p5_15858 : p5_15858.accept 5 ⟨⟨46080000000,51200000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_15873 : p5_15873.accept 5 ⟨⟨46080000000,51200000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_15858_15884 : f5_15858_15884.accept 5 ⟨⟨46080000000,51200000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_15858 done_p5_15873 (by decide +kernel)
theorem done_f5_15827_15884 : f5_15827_15884.accept 5 ⟨⟨40960000000,51200000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_15827_15853 done_f5_15858_15884 (by decide +kernel)
theorem done_f5_15764_15884 : f5_15764_15884.accept 5 ⟨⟨40960000000,51200000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_15764_15821 done_f5_15827_15884 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
