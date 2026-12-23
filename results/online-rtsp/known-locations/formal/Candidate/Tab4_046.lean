import Candidate.Sheet4_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_5853 : p4_5853.accept 4 ⟨⟨51200000000,56320000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5880 : p4_5880.accept 4 ⟨⟨51200000000,56320000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5853_5898 : f4_5853_5898.accept 4 ⟨⟨51200000000,56320000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5853 done_p4_5880 (by decide +kernel)
theorem done_p4_5905 : p4_5905.accept 4 ⟨⟨56320000000,58880000000⟩,⟨143360000000,145920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5918 : p4_5918.accept 4 ⟨⟨56320000000,58880000000⟩,⟨145920000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5905_5929 : f4_5905_5929.accept 4 ⟨⟨56320000000,58880000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5905 done_p4_5918 (by decide +kernel)
theorem done_p4_5934 : p4_5934.accept 4 ⟨⟨58880000000,61440000000⟩,⟨143360000000,145920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5949 : p4_5949.accept 4 ⟨⟨58880000000,61440000000⟩,⟨145920000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5934_5960 : f4_5934_5960.accept 4 ⟨⟨58880000000,61440000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5934 done_p4_5949 (by decide +kernel)
theorem done_f4_5905_5960 : f4_5905_5960.accept 4 ⟨⟨56320000000,61440000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5905_5929 done_f4_5934_5960 (by decide +kernel)
theorem done_p4_5966 : p4_5966.accept 4 ⟨⟨56320000000,58880000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5987 : p4_5987.accept 4 ⟨⟨58880000000,61440000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5966_6007 : f4_5966_6007.accept 4 ⟨⟨56320000000,61440000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_5966 done_p4_5987 (by decide +kernel)
theorem done_f4_5905_6007 : f4_5905_6007.accept 4 ⟨⟨56320000000,61440000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_5905_5960 done_f4_5966_6007 (by decide +kernel)
theorem done_f4_5853_6007 : f4_5853_6007.accept 4 ⟨⟨51200000000,61440000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5853_5898 done_f4_5905_6007 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
