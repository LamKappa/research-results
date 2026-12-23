import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_18408 : p4_18408.accept 4 ⟨⟨112640000000,115200000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18427 : p4_18427.accept 4 ⟨⟨115200000000,117760000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18408_18447 : f4_18408_18447.accept 4 ⟨⟨112640000000,117760000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18408 done_p4_18427 (by decide +kernel)
theorem done_p4_18452 : p4_18452.accept 4 ⟨⟨112640000000,115200000000⟩,⟨189440000000,192000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18467 : p4_18467.accept 4 ⟨⟨112640000000,113920000000⟩,⟨192000000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18473 : p4_18473.accept 4 ⟨⟨113920000000,115200000000⟩,⟨192000000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18467_18493 : f4_18467_18493.accept 4 ⟨⟨112640000000,115200000000⟩,⟨192000000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18467 done_p4_18473 (by decide +kernel)
theorem done_f4_18452_18493 : f4_18452_18493.accept 4 ⟨⟨112640000000,115200000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18452 done_f4_18467_18493 (by decide +kernel)
theorem done_p4_18497 : p4_18497.accept 4 ⟨⟨115200000000,117760000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18452_18520 : f4_18452_18520.accept 4 ⟨⟨112640000000,117760000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18452_18493 done_p4_18497 (by decide +kernel)
theorem done_f4_18408_18520 : f4_18408_18520.accept 4 ⟨⟨112640000000,117760000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18408_18447 done_f4_18452_18520 (by decide +kernel)
theorem done_p4_18526 : p4_18526.accept 4 ⟨⟨117760000000,122880000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18548 : p4_18548.accept 4 ⟨⟨117760000000,122880000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18526_18563 : f4_18526_18563.accept 4 ⟨⟨117760000000,122880000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_18526 done_p4_18548 (by decide +kernel)
theorem done_f4_18408_18563 : f4_18408_18563.accept 4 ⟨⟨112640000000,122880000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18408_18520 done_f4_18526_18563 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
