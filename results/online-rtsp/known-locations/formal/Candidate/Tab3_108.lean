import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_13951 : p3_13951.accept 3 ⟨⟨51200000000,56320000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13974 : p3_13974.accept 3 ⟨⟨56320000000,61440000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13951_13996 : f3_13951_13996.accept 3 ⟨⟨51200000000,61440000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_13951 done_p3_13974 (by decide +kernel)
theorem done_p3_14002 : p3_14002.accept 3 ⟨⟨51200000000,56320000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14027 : p3_14027.accept 3 ⟨⟨56320000000,61440000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14002_14031 : f3_14002_14031.accept 3 ⟨⟨51200000000,61440000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14002 done_p3_14027 (by decide +kernel)
theorem done_f3_13951_14031 : f3_13951_14031.accept 3 ⟨⟨51200000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13951_13996 done_f3_14002_14031 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
