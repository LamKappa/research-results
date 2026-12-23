import Candidate.Sheet0_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_913 : p0_913.accept 0 ⟨⟨10240000000,15360000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_928 : p0_928.accept 0 ⟨⟨10240000000,15360000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_913_939 : f0_913_939.accept 0 ⟨⟨10240000000,15360000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_913 done_p0_928 (by decide +kernel)
theorem done_p0_944 : p0_944.accept 0 ⟨⟨15360000000,20480000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_959 : p0_959.accept 0 ⟨⟨15360000000,20480000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_944_970 : f0_944_970.accept 0 ⟨⟨15360000000,20480000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_944 done_p0_959 (by decide +kernel)
theorem done_f0_913_970 : f0_913_970.accept 0 ⟨⟨10240000000,20480000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_913_939 done_f0_944_970 (by decide +kernel)
theorem done_p0_976 : p0_976.accept 0 ⟨⟨10240000000,15360000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_991 : p0_991.accept 0 ⟨⟨10240000000,15360000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_976_1002 : f0_976_1002.accept 0 ⟨⟨10240000000,15360000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_976 done_p0_991 (by decide +kernel)
theorem done_p0_1007 : p0_1007.accept 0 ⟨⟨15360000000,20480000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1022 : p0_1022.accept 0 ⟨⟨15360000000,20480000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1007_1033 : f0_1007_1033.accept 0 ⟨⟨15360000000,20480000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1007 done_p0_1022 (by decide +kernel)
theorem done_f0_976_1033 : f0_976_1033.accept 0 ⟨⟨10240000000,20480000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_976_1002 done_f0_1007_1033 (by decide +kernel)
theorem done_f0_913_1033 : f0_913_1033.accept 0 ⟨⟨10240000000,20480000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_913_970 done_f0_976_1033 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
