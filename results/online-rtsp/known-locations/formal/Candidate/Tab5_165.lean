import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_20985 : p5_20985.accept 5 ⟨⟨92160000000,97280000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21000 : p5_21000.accept 5 ⟨⟨92160000000,97280000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20985_21011 : f5_20985_21011.accept 5 ⟨⟨92160000000,97280000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20985 done_p5_21000 (by decide +kernel)
theorem done_p5_21016 : p5_21016.accept 5 ⟨⟨97280000000,102400000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21031 : p5_21031.accept 5 ⟨⟨97280000000,102400000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21016_21042 : f5_21016_21042.accept 5 ⟨⟨97280000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21016 done_p5_21031 (by decide +kernel)
theorem done_f5_20985_21042 : f5_20985_21042.accept 5 ⟨⟨92160000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20985_21011 done_f5_21016_21042 (by decide +kernel)
theorem done_p5_21048 : p5_21048.accept 5 ⟨⟨92160000000,97280000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21063 : p5_21063.accept 5 ⟨⟨92160000000,97280000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21048_21074 : f5_21048_21074.accept 5 ⟨⟨92160000000,97280000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21048 done_p5_21063 (by decide +kernel)
theorem done_p5_21079 : p5_21079.accept 5 ⟨⟨97280000000,102400000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_21094 : p5_21094.accept 5 ⟨⟨97280000000,102400000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_21079_21105 : f5_21079_21105.accept 5 ⟨⟨97280000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_21079 done_p5_21094 (by decide +kernel)
theorem done_f5_21048_21105 : f5_21048_21105.accept 5 ⟨⟨92160000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_21048_21074 done_f5_21079_21105 (by decide +kernel)
theorem done_f5_20985_21105 : f5_20985_21105.accept 5 ⟨⟨92160000000,102400000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_20985_21042 done_f5_21048_21105 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
