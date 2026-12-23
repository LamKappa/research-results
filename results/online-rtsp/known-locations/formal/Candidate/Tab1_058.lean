import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_7046 : p1_7046.accept 1 ⟨⟨51200000000,53760000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7065 : p1_7065.accept 1 ⟨⟨53760000000,56320000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7046_7078 : f1_7046_7078.accept 1 ⟨⟨51200000000,56320000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7046 done_p1_7065 (by decide +kernel)
theorem done_p1_7083 : p1_7083.accept 1 ⟨⟨51200000000,53760000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7099 : p1_7099.accept 1 ⟨⟨53760000000,56320000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_7114 : p1_7114.accept 1 ⟨⟨53760000000,56320000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_7099_7123 : f1_7099_7123.accept 1 ⟨⟨53760000000,56320000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_7099 done_p1_7114 (by decide +kernel)
theorem done_f1_7083_7123 : f1_7083_7123.accept 1 ⟨⟨51200000000,56320000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_7083 done_f1_7099_7123 (by decide +kernel)
theorem done_f1_7046_7123 : f1_7046_7123.accept 1 ⟨⟨51200000000,56320000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_7046_7078 done_f1_7083_7123 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
