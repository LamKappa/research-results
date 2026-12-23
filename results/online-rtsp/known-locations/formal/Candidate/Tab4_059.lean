import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_7722 : p4_7722.accept 4 ⟨⟨76800000000,79360000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7743 : p4_7743.accept 4 ⟨⟨79360000000,81920000000⟩,⟨153600000000,156160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7767 : p4_7767.accept 4 ⟨⟨79360000000,81920000000⟩,⟨156160000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7743_7784 : f4_7743_7784.accept 4 ⟨⟨79360000000,81920000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7743 done_p4_7767 (by decide +kernel)
theorem done_f4_7722_7784 : f4_7722_7784.accept 4 ⟨⟨76800000000,81920000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7722 done_f4_7743_7784 (by decide +kernel)
theorem done_p4_7789 : p4_7789.accept 4 ⟨⟨76800000000,79360000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7801 : p4_7801.accept 4 ⟨⟨79360000000,81920000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7789_7821 : f4_7789_7821.accept 4 ⟨⟨76800000000,81920000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7789 done_p4_7801 (by decide +kernel)
theorem done_f4_7722_7821 : f4_7722_7821.accept 4 ⟨⟨76800000000,81920000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7722_7784 done_f4_7789_7821 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
