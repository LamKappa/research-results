import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_17190 : p3_17190.accept 3 ⟨⟨92160000000,97280000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17208 : p3_17208.accept 3 ⟨⟨92160000000,97280000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17190_17219 : f3_17190_17219.accept 3 ⟨⟨92160000000,97280000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_17190 done_p3_17208 (by decide +kernel)
theorem done_p3_17223 : p3_17223.accept 3 ⟨⟨97280000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_17190_17244 : f3_17190_17244.accept 3 ⟨⟨92160000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_17190_17219 done_p3_17223 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
