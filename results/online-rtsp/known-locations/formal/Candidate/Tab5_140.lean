import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_17937 : p5_17937.accept 5 ⟨⟨51200000000,56320000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17952 : p5_17952.accept 5 ⟨⟨51200000000,56320000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17937_17961 : f5_17937_17961.accept 5 ⟨⟨51200000000,56320000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17937 done_p5_17952 (by decide +kernel)
theorem done_p5_17966 : p5_17966.accept 5 ⟨⟨56320000000,61440000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17937_17988 : f5_17937_17988.accept 5 ⟨⟨51200000000,61440000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17937_17961 done_p5_17966 (by decide +kernel)
theorem done_p5_17994 : p5_17994.accept 5 ⟨⟨51200000000,56320000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18020 : p5_18020.accept 5 ⟨⟨56320000000,61440000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18034 : p5_18034.accept 5 ⟨⟨56320000000,61440000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18020_18045 : f5_18020_18045.accept 5 ⟨⟨56320000000,61440000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18020 done_p5_18034 (by decide +kernel)
theorem done_f5_17994_18045 : f5_17994_18045.accept 5 ⟨⟨51200000000,61440000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_17994 done_f5_18020_18045 (by decide +kernel)
theorem done_f5_17937_18045 : f5_17937_18045.accept 5 ⟨⟨51200000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17937_17988 done_f5_17994_18045 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
