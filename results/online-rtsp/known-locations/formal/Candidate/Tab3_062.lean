import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_7923 : p3_7923.accept 3 ⟨⟨51200000000,53760000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7941 : p3_7941.accept 3 ⟨⟨51200000000,53760000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7923_7952 : f3_7923_7952.accept 3 ⟨⟨51200000000,53760000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7923 done_p3_7941 (by decide +kernel)
theorem done_p3_7956 : p3_7956.accept 3 ⟨⟨53760000000,56320000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7968 : p3_7968.accept 3 ⟨⟨53760000000,56320000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7956_7989 : f3_7956_7989.accept 3 ⟨⟨53760000000,56320000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7956 done_p3_7968 (by decide +kernel)
theorem done_f3_7923_7989 : f3_7923_7989.accept 3 ⟨⟨51200000000,56320000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7923_7952 done_f3_7956_7989 (by decide +kernel)
theorem done_p3_7995 : p3_7995.accept 3 ⟨⟨51200000000,53760000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8014 : p3_8014.accept 3 ⟨⟨51200000000,53760000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7995_8031 : f3_7995_8031.accept 3 ⟨⟨51200000000,53760000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7995 done_p3_8014 (by decide +kernel)
theorem done_p3_8036 : p3_8036.accept 3 ⟨⟨53760000000,56320000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8051 : p3_8051.accept 3 ⟨⟨53760000000,56320000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8036_8062 : f3_8036_8062.accept 3 ⟨⟨53760000000,56320000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8036 done_p3_8051 (by decide +kernel)
theorem done_f3_7995_8062 : f3_7995_8062.accept 3 ⟨⟨51200000000,56320000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7995_8031 done_f3_8036_8062 (by decide +kernel)
theorem done_f3_7923_8062 : f3_7923_8062.accept 3 ⟨⟨51200000000,56320000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7923_7989 done_f3_7995_8062 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
