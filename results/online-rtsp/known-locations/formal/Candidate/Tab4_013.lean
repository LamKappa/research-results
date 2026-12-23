import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_1768 : p4_1768.accept 4 ⟨⟨40960000000,46080000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1780 : p4_1780.accept 4 ⟨⟨46080000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1768_1798 : f4_1768_1798.accept 4 ⟨⟨40960000000,51200000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1768 done_p4_1780 (by decide +kernel)
theorem done_p4_1803 : p4_1803.accept 4 ⟨⟨40960000000,46080000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1827 : p4_1827.accept 4 ⟨⟨46080000000,51200000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1803_1835 : f4_1803_1835.accept 4 ⟨⟨40960000000,51200000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1803 done_p4_1827 (by decide +kernel)
theorem done_f4_1768_1835 : f4_1768_1835.accept 4 ⟨⟨40960000000,51200000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1768_1798 done_f4_1803_1835 (by decide +kernel)
theorem done_p4_1841 : p4_1841.accept 4 ⟨⟨51200000000,56320000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1858 : p4_1858.accept 4 ⟨⟨56320000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1841_1869 : f4_1841_1869.accept 4 ⟨⟨51200000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1841 done_p4_1858 (by decide +kernel)
theorem done_p4_1875 : p4_1875.accept 4 ⟨⟨51200000000,56320000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1889 : p4_1889.accept 4 ⟨⟨56320000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1875_1902 : f4_1875_1902.accept 4 ⟨⟨51200000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1875 done_p4_1889 (by decide +kernel)
theorem done_f4_1841_1902 : f4_1841_1902.accept 4 ⟨⟨51200000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1841_1869 done_f4_1875_1902 (by decide +kernel)
theorem done_f4_1768_1902 : f4_1768_1902.accept 4 ⟨⟨40960000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_1768_1835 done_f4_1841_1902 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
