import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_8007 : p4_8007.accept 4 ⟨⟨51200000000,53760000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8022 : p4_8022.accept 4 ⟨⟨53760000000,56320000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8007_8031 : f4_8007_8031.accept 4 ⟨⟨51200000000,56320000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8007 done_p4_8022 (by decide +kernel)
theorem done_p4_8036 : p4_8036.accept 4 ⟨⟨51200000000,53760000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8051 : p4_8051.accept 4 ⟨⟨53760000000,56320000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8036_8062 : f4_8036_8062.accept 4 ⟨⟨51200000000,56320000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8036 done_p4_8051 (by decide +kernel)
theorem done_f4_8007_8062 : f4_8007_8062.accept 4 ⟨⟨51200000000,56320000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8007_8031 done_f4_8036_8062 (by decide +kernel)
theorem done_p4_8068 : p4_8068.accept 4 ⟨⟨56320000000,61440000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8086 : p4_8086.accept 4 ⟨⟨56320000000,61440000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8068_8105 : f4_8068_8105.accept 4 ⟨⟨56320000000,61440000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8068 done_p4_8086 (by decide +kernel)
theorem done_f4_8007_8105 : f4_8007_8105.accept 4 ⟨⟨51200000000,61440000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8007_8062 done_f4_8068_8105 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
