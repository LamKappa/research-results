import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_6558 : p2_6558.accept 2 ⟨⟨92160000000,94720000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6583 : p2_6583.accept 2 ⟨⟨92160000000,94720000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6558_6594 : f2_6558_6594.accept 2 ⟨⟨92160000000,94720000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_6558 done_p2_6583 (by decide +kernel)
theorem done_p2_6599 : p2_6599.accept 2 ⟨⟨94720000000,97280000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6558_6609 : f2_6558_6609.accept 2 ⟨⟨92160000000,97280000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6558_6594 done_p2_6599 (by decide +kernel)
theorem done_p2_6615 : p2_6615.accept 2 ⟨⟨92160000000,97280000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6558_6634 : f2_6558_6634.accept 2 ⟨⟨92160000000,97280000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_6558_6609 done_p2_6615 (by decide +kernel)
theorem done_p2_6639 : p2_6639.accept 2 ⟨⟨97280000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6558_6661 : f2_6558_6661.accept 2 ⟨⟨92160000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_6558_6634 done_p2_6639 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
