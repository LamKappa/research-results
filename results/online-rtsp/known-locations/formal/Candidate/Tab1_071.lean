import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_8632 : p1_8632.accept 1 ⟨⟨40960000000,46080000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8658 : p1_8658.accept 1 ⟨⟨46080000000,51200000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8632_8669 : f1_8632_8669.accept 1 ⟨⟨40960000000,51200000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8632 done_p1_8658 (by decide +kernel)
theorem done_p1_8675 : p1_8675.accept 1 ⟨⟨40960000000,46080000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8693 : p1_8693.accept 1 ⟨⟨46080000000,51200000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8675_8704 : f1_8675_8704.accept 1 ⟨⟨40960000000,51200000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8675 done_p1_8693 (by decide +kernel)
theorem done_f1_8632_8704 : f1_8632_8704.accept 1 ⟨⟨40960000000,51200000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8632_8669 done_f1_8675_8704 (by decide +kernel)
theorem done_p1_8711 : p1_8711.accept 1 ⟨⟨51200000000,56320000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8732 : p1_8732.accept 1 ⟨⟨56320000000,61440000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8746 : p1_8746.accept 1 ⟨⟨56320000000,61440000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8732_8756 : f1_8732_8756.accept 1 ⟨⟨56320000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8732 done_p1_8746 (by decide +kernel)
theorem done_f1_8711_8756 : f1_8711_8756.accept 1 ⟨⟨51200000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8711 done_f1_8732_8756 (by decide +kernel)
theorem done_p1_8761 : p1_8761.accept 1 ⟨⟨51200000000,56320000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8774 : p1_8774.accept 1 ⟨⟨56320000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8761_8787 : f1_8761_8787.accept 1 ⟨⟨51200000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8761 done_p1_8774 (by decide +kernel)
theorem done_f1_8711_8787 : f1_8711_8787.accept 1 ⟨⟨51200000000,61440000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8711_8756 done_f1_8761_8787 (by decide +kernel)
theorem done_f1_8632_8787 : f1_8632_8787.accept 1 ⟨⟨40960000000,61440000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8632_8704 done_f1_8711_8787 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
