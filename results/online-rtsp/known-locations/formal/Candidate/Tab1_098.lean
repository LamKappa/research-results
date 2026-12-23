import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_11802 : p1_11802.accept 1 ⟨⟨102400000000,112640000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11817 : p1_11817.accept 1 ⟨⟨102400000000,112640000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11802_11828 : f1_11802_11828.accept 1 ⟨⟨102400000000,112640000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11802 done_p1_11817 (by decide +kernel)
theorem done_p1_11833 : p1_11833.accept 1 ⟨⟨112640000000,122880000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11848 : p1_11848.accept 1 ⟨⟨112640000000,122880000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11833_11859 : f1_11833_11859.accept 1 ⟨⟨112640000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11833 done_p1_11848 (by decide +kernel)
theorem done_f1_11802_11859 : f1_11802_11859.accept 1 ⟨⟨102400000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11802_11828 done_f1_11833_11859 (by decide +kernel)
theorem done_p1_11865 : p1_11865.accept 1 ⟨⟨102400000000,112640000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11889 : p1_11889.accept 1 ⟨⟨102400000000,112640000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11865_11903 : f1_11865_11903.accept 1 ⟨⟨102400000000,112640000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11865 done_p1_11889 (by decide +kernel)
theorem done_p1_11908 : p1_11908.accept 1 ⟨⟨112640000000,122880000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11925 : p1_11925.accept 1 ⟨⟨112640000000,122880000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11908_11936 : f1_11908_11936.accept 1 ⟨⟨112640000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11908 done_p1_11925 (by decide +kernel)
theorem done_f1_11865_11936 : f1_11865_11936.accept 1 ⟨⟨102400000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11865_11903 done_f1_11908_11936 (by decide +kernel)
theorem done_f1_11802_11936 : f1_11802_11936.accept 1 ⟨⟨102400000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11802_11859 done_f1_11865_11936 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
