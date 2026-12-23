import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_9926 : p3_9926.accept 3 ⟨⟨51200000000,53760000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9941 : p3_9941.accept 3 ⟨⟨51200000000,53760000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9926_9952 : f3_9926_9952.accept 3 ⟨⟨51200000000,53760000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9926 done_p3_9941 (by decide +kernel)
theorem done_p3_9956 : p3_9956.accept 3 ⟨⟨53760000000,56320000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9926_9967 : f3_9926_9967.accept 3 ⟨⟨51200000000,56320000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9926_9952 done_p3_9956 (by decide +kernel)
theorem done_p3_9973 : p3_9973.accept 3 ⟨⟨51200000000,53760000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9993 : p3_9993.accept 3 ⟨⟨53760000000,56320000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9973_10008 : f3_9973_10008.accept 3 ⟨⟨51200000000,56320000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9973 done_p3_9993 (by decide +kernel)
theorem done_f3_9926_10008 : f3_9926_10008.accept 3 ⟨⟨51200000000,56320000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9926_9967 done_f3_9973_10008 (by decide +kernel)
theorem done_p3_10013 : p3_10013.accept 3 ⟨⟨56320000000,61440000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10035 : p3_10035.accept 3 ⟨⟨56320000000,61440000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10013_10049 : f3_10013_10049.accept 3 ⟨⟨56320000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10013 done_p3_10035 (by decide +kernel)
theorem done_f3_9926_10049 : f3_9926_10049.accept 3 ⟨⟨51200000000,61440000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9926_10008 done_f3_10013_10049 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
