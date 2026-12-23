import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_9781 : p3_9781.accept 3 ⟨⟨51200000000,53760000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9803 : p3_9803.accept 3 ⟨⟨53760000000,56320000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9781_9814 : f3_9781_9814.accept 3 ⟨⟨51200000000,56320000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9781 done_p3_9803 (by decide +kernel)
theorem done_p3_9820 : p3_9820.accept 3 ⟨⟨51200000000,53760000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9846 : p3_9846.accept 3 ⟨⟨53760000000,56320000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9820_9857 : f3_9820_9857.accept 3 ⟨⟨51200000000,56320000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9820 done_p3_9846 (by decide +kernel)
theorem done_f3_9781_9857 : f3_9781_9857.accept 3 ⟨⟨51200000000,56320000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9781_9814 done_f3_9820_9857 (by decide +kernel)
theorem done_p3_9863 : p3_9863.accept 3 ⟨⟨56320000000,58880000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9877 : p3_9877.accept 3 ⟨⟨58880000000,61440000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9863_9887 : f3_9863_9887.accept 3 ⟨⟨56320000000,61440000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9863 done_p3_9877 (by decide +kernel)
theorem done_p3_9891 : p3_9891.accept 3 ⟨⟨56320000000,58880000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9904 : p3_9904.accept 3 ⟨⟨58880000000,61440000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9891_9918 : f3_9891_9918.accept 3 ⟨⟨56320000000,61440000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9891 done_p3_9904 (by decide +kernel)
theorem done_f3_9863_9918 : f3_9863_9918.accept 3 ⟨⟨56320000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9863_9887 done_f3_9891_9918 (by decide +kernel)
theorem done_f3_9781_9918 : f3_9781_9918.accept 3 ⟨⟨51200000000,61440000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9781_9857 done_f3_9863_9918 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
