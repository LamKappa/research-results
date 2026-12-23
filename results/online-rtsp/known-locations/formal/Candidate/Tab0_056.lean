import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_6746 : p0_6746.accept 0 ⟨⟨40960000000,46080000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6765 : p0_6765.accept 0 ⟨⟨46080000000,51200000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6746_6780 : f0_6746_6780.accept 0 ⟨⟨40960000000,51200000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6746 done_p0_6765 (by decide +kernel)
theorem done_p0_6784 : p0_6784.accept 0 ⟨⟨40960000000,51200000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6746_6807 : f0_6746_6807.accept 0 ⟨⟨40960000000,51200000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6746_6780 done_p0_6784 (by decide +kernel)
theorem done_p0_6814 : p0_6814.accept 0 ⟨⟨51200000000,56320000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6837 : p0_6837.accept 0 ⟨⟨56320000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6814_6849 : f0_6814_6849.accept 0 ⟨⟨51200000000,61440000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6814 done_p0_6837 (by decide +kernel)
theorem done_p0_6855 : p0_6855.accept 0 ⟨⟨51200000000,56320000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6873 : p0_6873.accept 0 ⟨⟨56320000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6855_6884 : f0_6855_6884.accept 0 ⟨⟨51200000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6855 done_p0_6873 (by decide +kernel)
theorem done_f0_6814_6884 : f0_6814_6884.accept 0 ⟨⟨51200000000,61440000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6814_6849 done_f0_6855_6884 (by decide +kernel)
theorem done_f0_6746_6884 : f0_6746_6884.accept 0 ⟨⟨40960000000,61440000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6746_6807 done_f0_6814_6884 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
