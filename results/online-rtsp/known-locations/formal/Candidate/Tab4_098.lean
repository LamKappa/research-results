import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_12686 : p4_12686.accept 4 ⟨⟨102400000000,112640000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12699 : p4_12699.accept 4 ⟨⟨102400000000,112640000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12686_12714 : f4_12686_12714.accept 4 ⟨⟨102400000000,112640000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12686 done_p4_12699 (by decide +kernel)
theorem done_p4_12719 : p4_12719.accept 4 ⟨⟨112640000000,122880000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12734 : p4_12734.accept 4 ⟨⟨112640000000,122880000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12719_12745 : f4_12719_12745.accept 4 ⟨⟨112640000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12719 done_p4_12734 (by decide +kernel)
theorem done_f4_12686_12745 : f4_12686_12745.accept 4 ⟨⟨102400000000,122880000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12686_12714 done_f4_12719_12745 (by decide +kernel)
theorem done_p4_12752 : p4_12752.accept 4 ⟨⟨102400000000,112640000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12779 : p4_12779.accept 4 ⟨⟨102400000000,112640000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12752_12799 : f4_12752_12799.accept 4 ⟨⟨102400000000,112640000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12752 done_p4_12779 (by decide +kernel)
theorem done_p4_12804 : p4_12804.accept 4 ⟨⟨112640000000,122880000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12819 : p4_12819.accept 4 ⟨⟨112640000000,122880000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12804_12834 : f4_12804_12834.accept 4 ⟨⟨112640000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12804 done_p4_12819 (by decide +kernel)
theorem done_f4_12752_12834 : f4_12752_12834.accept 4 ⟨⟨102400000000,122880000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12752_12799 done_f4_12804_12834 (by decide +kernel)
theorem done_f4_12686_12834 : f4_12686_12834.accept 4 ⟨⟨102400000000,122880000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12686_12745 done_f4_12752_12834 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
