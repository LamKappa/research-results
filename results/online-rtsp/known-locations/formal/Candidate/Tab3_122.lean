import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_15670 : p3_15670.accept 3 ⟨⟨102400000000,112640000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15689 : p3_15689.accept 3 ⟨⟨102400000000,107520000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15700 : p3_15700.accept 3 ⟨⟨102400000000,107520000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15689_15715 : f3_15689_15715.accept 3 ⟨⟨102400000000,107520000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15689 done_p3_15700 (by decide +kernel)
theorem done_p3_15720 : p3_15720.accept 3 ⟨⟨107520000000,112640000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15689_15734 : f3_15689_15734.accept 3 ⟨⟨102400000000,112640000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15689_15715 done_p3_15720 (by decide +kernel)
theorem done_f3_15670_15734 : f3_15670_15734.accept 3 ⟨⟨102400000000,112640000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15670 done_f3_15689_15734 (by decide +kernel)
theorem done_p3_15739 : p3_15739.accept 3 ⟨⟨112640000000,117760000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15755 : p3_15755.accept 3 ⟨⟨117760000000,122880000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15771 : p3_15771.accept 3 ⟨⟨117760000000,122880000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15755_15788 : f3_15755_15788.accept 3 ⟨⟨117760000000,122880000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15755 done_p3_15771 (by decide +kernel)
theorem done_f3_15739_15788 : f3_15739_15788.accept 3 ⟨⟨112640000000,122880000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15739 done_f3_15755_15788 (by decide +kernel)
theorem done_p3_15792 : p3_15792.accept 3 ⟨⟨112640000000,117760000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15813 : p3_15813.accept 3 ⟨⟨117760000000,122880000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15792_15823 : f3_15792_15823.accept 3 ⟨⟨112640000000,122880000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15792 done_p3_15813 (by decide +kernel)
theorem done_f3_15739_15823 : f3_15739_15823.accept 3 ⟨⟨112640000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15739_15788 done_f3_15792_15823 (by decide +kernel)
theorem done_f3_15670_15823 : f3_15670_15823.accept 3 ⟨⟨102400000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_15670_15734 done_f3_15739_15823 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
