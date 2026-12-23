import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_6769 : p3_6769.accept 3 ⟨⟨40960000000,43520000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6795 : p3_6795.accept 3 ⟨⟨43520000000,46080000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6808 : p3_6808.accept 3 ⟨⟨43520000000,46080000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6795_6819 : f3_6795_6819.accept 3 ⟨⟨43520000000,46080000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6795 done_p3_6808 (by decide +kernel)
theorem done_f3_6769_6819 : f3_6769_6819.accept 3 ⟨⟨40960000000,46080000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6769 done_f3_6795_6819 (by decide +kernel)
theorem done_p3_6824 : p3_6824.accept 3 ⟨⟨40960000000,43520000000⟩,⟨56320000000,58880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6835 : p3_6835.accept 3 ⟨⟨40960000000,43520000000⟩,⟨58880000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6824_6857 : f3_6824_6857.accept 3 ⟨⟨40960000000,43520000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6824 done_p3_6835 (by decide +kernel)
theorem done_p3_6860 : p3_6860.accept 3 ⟨⟨43520000000,46080000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6824_6864 : f3_6824_6864.accept 3 ⟨⟨40960000000,46080000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6824_6857 done_p3_6860 (by decide +kernel)
theorem done_f3_6769_6864 : f3_6769_6864.accept 3 ⟨⟨40960000000,46080000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6769_6819 done_f3_6824_6864 (by decide +kernel)
theorem done_p3_6870 : p3_6870.accept 3 ⟨⟨46080000000,48640000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6886 : p3_6886.accept 3 ⟨⟨48640000000,51200000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6870_6896 : f3_6870_6896.accept 3 ⟨⟨46080000000,51200000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6870 done_p3_6886 (by decide +kernel)
theorem done_p3_6901 : p3_6901.accept 3 ⟨⟨46080000000,51200000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6870_6917 : f3_6870_6917.accept 3 ⟨⟨46080000000,51200000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6870_6896 done_p3_6901 (by decide +kernel)
theorem done_f3_6769_6917 : f3_6769_6917.accept 3 ⟨⟨40960000000,51200000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6769_6864 done_f3_6870_6917 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
