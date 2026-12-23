import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_20175 : p3_20175.accept 3 ⟨⟨122880000000,125440000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20184 : p3_20184.accept 3 ⟨⟨125440000000,128000000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20175_20204 : f3_20175_20204.accept 3 ⟨⟨122880000000,128000000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20175 done_p3_20184 (by decide +kernel)
theorem done_p3_20209 : p3_20209.accept 3 ⟨⟨122880000000,125440000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20233 : p3_20233.accept 3 ⟨⟨125440000000,128000000000⟩,⟨189440000000,192000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20249 : p3_20249.accept 3 ⟨⟨125440000000,126720000000⟩,⟨192000000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20259 : p3_20259.accept 3 ⟨⟨126720000000,127360000000⟩,⟨192000000000,192640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20272 : p3_20272.accept 3 ⟨⟨126720000000,127360000000⟩,⟨192640000000,193280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20259_20283 : f3_20259_20283.accept 3 ⟨⟨126720000000,127360000000⟩,⟨192000000000,193280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20259 done_p3_20272 (by decide +kernel)
theorem done_p3_20284 : p3_20284.accept 3 ⟨⟨127360000000,128000000000⟩,⟨192000000000,193280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20259_20284 : f3_20259_20284.accept 3 ⟨⟨126720000000,128000000000⟩,⟨192000000000,193280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20259_20283 done_p3_20284 (by decide +kernel)
theorem done_p3_20288 : p3_20288.accept 3 ⟨⟨126720000000,128000000000⟩,⟨193280000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20259_20299 : f3_20259_20299.accept 3 ⟨⟨126720000000,128000000000⟩,⟨192000000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20259_20284 done_p3_20288 (by decide +kernel)
theorem done_f3_20249_20299 : f3_20249_20299.accept 3 ⟨⟨125440000000,128000000000⟩,⟨192000000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20249 done_f3_20259_20299 (by decide +kernel)
theorem done_f3_20233_20299 : f3_20233_20299.accept 3 ⟨⟨125440000000,128000000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20233 done_f3_20249_20299 (by decide +kernel)
theorem done_f3_20209_20299 : f3_20209_20299.accept 3 ⟨⟨122880000000,128000000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20209 done_f3_20233_20299 (by decide +kernel)
theorem done_f3_20175_20299 : f3_20175_20299.accept 3 ⟨⟨122880000000,128000000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_20175_20204 done_f3_20209_20299 (by decide +kernel)
theorem done_p3_20304 : p3_20304.accept 3 ⟨⟨128000000000,133120000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20319 : p3_20319.accept 3 ⟨⟨128000000000,133120000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20304_20340 : f3_20304_20340.accept 3 ⟨⟨128000000000,133120000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20304 done_p3_20319 (by decide +kernel)
theorem done_f3_20175_20340 : f3_20175_20340.accept 3 ⟨⟨122880000000,133120000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_20175_20299 done_f3_20304_20340 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
