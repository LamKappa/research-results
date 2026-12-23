import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_6043 : p5_6043.accept 5 ⟨⟨25600000000,28160000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6058 : p5_6058.accept 5 ⟨⟨25600000000,28160000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6043_6069 : f5_6043_6069.accept 5 ⟨⟨25600000000,28160000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6043 done_p5_6058 (by decide +kernel)
theorem done_p5_6074 : p5_6074.accept 5 ⟨⟨28160000000,30720000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6089 : p5_6089.accept 5 ⟨⟨28160000000,30720000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6074_6100 : f5_6074_6100.accept 5 ⟨⟨28160000000,30720000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6074 done_p5_6089 (by decide +kernel)
theorem done_f5_6043_6100 : f5_6043_6100.accept 5 ⟨⟨25600000000,30720000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6043_6069 done_f5_6074_6100 (by decide +kernel)
theorem done_p5_6106 : p5_6106.accept 5 ⟨⟨25600000000,28160000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6121 : p5_6121.accept 5 ⟨⟨25600000000,28160000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6106_6132 : f5_6106_6132.accept 5 ⟨⟨25600000000,28160000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6106 done_p5_6121 (by decide +kernel)
theorem done_p5_6137 : p5_6137.accept 5 ⟨⟨28160000000,30720000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6152 : p5_6152.accept 5 ⟨⟨28160000000,30720000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6137_6163 : f5_6137_6163.accept 5 ⟨⟨28160000000,30720000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6137 done_p5_6152 (by decide +kernel)
theorem done_f5_6106_6163 : f5_6106_6163.accept 5 ⟨⟨25600000000,30720000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6106_6132 done_f5_6137_6163 (by decide +kernel)
theorem done_f5_6043_6163 : f5_6043_6163.accept 5 ⟨⟨25600000000,30720000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_6043_6100 done_f5_6106_6163 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
