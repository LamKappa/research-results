import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_7191 : p2_7191.accept 2 ⟨⟨92160000000,97280000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7206 : p2_7206.accept 2 ⟨⟨92160000000,97280000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7191_7215 : f2_7191_7215.accept 2 ⟨⟨92160000000,97280000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7191 done_p2_7206 (by decide +kernel)
theorem done_p2_7220 : p2_7220.accept 2 ⟨⟨97280000000,102400000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7245 : p2_7245.accept 2 ⟨⟨97280000000,102400000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7220_7262 : f2_7220_7262.accept 2 ⟨⟨97280000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7220 done_p2_7245 (by decide +kernel)
theorem done_f2_7191_7262 : f2_7191_7262.accept 2 ⟨⟨92160000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7191_7215 done_f2_7220_7262 (by decide +kernel)
theorem done_p2_7267 : p2_7267.accept 2 ⟨⟨92160000000,97280000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7291 : p2_7291.accept 2 ⟨⟨92160000000,97280000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7267_7298 : f2_7267_7298.accept 2 ⟨⟨92160000000,97280000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7267 done_p2_7291 (by decide +kernel)
theorem done_p2_7302 : p2_7302.accept 2 ⟨⟨97280000000,102400000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7267_7317 : f2_7267_7317.accept 2 ⟨⟨92160000000,102400000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7267_7298 done_p2_7302 (by decide +kernel)
theorem done_f2_7191_7317 : f2_7191_7317.accept 2 ⟨⟨92160000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_7191_7262 done_f2_7267_7317 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
