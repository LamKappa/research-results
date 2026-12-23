import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_957 : p1_957.accept 1 ⟨⟨10240000000,15360000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_972 : p1_972.accept 1 ⟨⟨10240000000,15360000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_957_983 : f1_957_983.accept 1 ⟨⟨10240000000,15360000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_957 done_p1_972 (by decide +kernel)
theorem done_p1_988 : p1_988.accept 1 ⟨⟨15360000000,20480000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1005 : p1_1005.accept 1 ⟨⟨15360000000,20480000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_988_1018 : f1_988_1018.accept 1 ⟨⟨15360000000,20480000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_988 done_p1_1005 (by decide +kernel)
theorem done_f1_957_1018 : f1_957_1018.accept 1 ⟨⟨10240000000,20480000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_957_983 done_f1_988_1018 (by decide +kernel)
theorem done_p1_1024 : p1_1024.accept 1 ⟨⟨10240000000,15360000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1039 : p1_1039.accept 1 ⟨⟨10240000000,15360000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1024_1050 : f1_1024_1050.accept 1 ⟨⟨10240000000,15360000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1024 done_p1_1039 (by decide +kernel)
theorem done_p1_1055 : p1_1055.accept 1 ⟨⟨15360000000,20480000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1070 : p1_1070.accept 1 ⟨⟨15360000000,20480000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1055_1081 : f1_1055_1081.accept 1 ⟨⟨15360000000,20480000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1055 done_p1_1070 (by decide +kernel)
theorem done_f1_1024_1081 : f1_1024_1081.accept 1 ⟨⟨10240000000,20480000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1024_1050 done_f1_1055_1081 (by decide +kernel)
theorem done_f1_957_1081 : f1_957_1081.accept 1 ⟨⟨10240000000,20480000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_957_1018 done_f1_1024_1081 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
