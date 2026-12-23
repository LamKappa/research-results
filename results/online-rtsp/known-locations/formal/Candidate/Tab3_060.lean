import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_7690 : p3_7690.accept 3 ⟨⟨46080000000,48640000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7707 : p3_7707.accept 3 ⟨⟨46080000000,48640000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7690_7722 : f3_7690_7722.accept 3 ⟨⟨46080000000,48640000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7690 done_p3_7707 (by decide +kernel)
theorem done_p3_7728 : p3_7728.accept 3 ⟨⟨48640000000,49920000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7743 : p3_7743.accept 3 ⟨⟨49920000000,51200000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7728_7752 : f3_7728_7752.accept 3 ⟨⟨48640000000,51200000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7728 done_p3_7743 (by decide +kernel)
theorem done_p3_7757 : p3_7757.accept 3 ⟨⟨48640000000,51200000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7728_7777 : f3_7728_7777.accept 3 ⟨⟨48640000000,51200000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7728_7752 done_p3_7757 (by decide +kernel)
theorem done_f3_7690_7777 : f3_7690_7777.accept 3 ⟨⟨46080000000,51200000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7690_7722 done_f3_7728_7777 (by decide +kernel)
theorem done_p3_7783 : p3_7783.accept 3 ⟨⟨46080000000,48640000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7798 : p3_7798.accept 3 ⟨⟨46080000000,48640000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7783_7809 : f3_7783_7809.accept 3 ⟨⟨46080000000,48640000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7783 done_p3_7798 (by decide +kernel)
theorem done_p3_7814 : p3_7814.accept 3 ⟨⟨48640000000,51200000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7835 : p3_7835.accept 3 ⟨⟨48640000000,51200000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7814_7850 : f3_7814_7850.accept 3 ⟨⟨48640000000,51200000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7814 done_p3_7835 (by decide +kernel)
theorem done_f3_7783_7850 : f3_7783_7850.accept 3 ⟨⟨46080000000,51200000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7783_7809 done_f3_7814_7850 (by decide +kernel)
theorem done_f3_7690_7850 : f3_7690_7850.accept 3 ⟨⟨46080000000,51200000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7690_7777 done_f3_7783_7850 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
