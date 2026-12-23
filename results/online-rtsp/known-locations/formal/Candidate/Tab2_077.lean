import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8767 : p2_8767.accept 2 ⟨⟨112640000000,117760000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8783 : p2_8783.accept 2 ⟨⟨112640000000,117760000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8767_8791 : f2_8767_8791.accept 2 ⟨⟨112640000000,117760000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8767 done_p2_8783 (by decide +kernel)
theorem done_p2_8796 : p2_8796.accept 2 ⟨⟨117760000000,122880000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8811 : p2_8811.accept 2 ⟨⟨117760000000,122880000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8796_8820 : f2_8796_8820.accept 2 ⟨⟨117760000000,122880000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8796 done_p2_8811 (by decide +kernel)
theorem done_f2_8767_8820 : f2_8767_8820.accept 2 ⟨⟨112640000000,122880000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8767_8791 done_f2_8796_8820 (by decide +kernel)
theorem done_p2_8826 : p2_8826.accept 2 ⟨⟨112640000000,117760000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8849 : p2_8849.accept 2 ⟨⟨117760000000,122880000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8826_8859 : f2_8826_8859.accept 2 ⟨⟨112640000000,122880000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8826 done_p2_8849 (by decide +kernel)
theorem done_f2_8767_8859 : f2_8767_8859.accept 2 ⟨⟨112640000000,122880000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8767_8820 done_f2_8826_8859 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
