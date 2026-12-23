import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_9968 : p4_9968.accept 4 ⟨⟨51200000000,56320000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9981 : p4_9981.accept 4 ⟨⟨56320000000,61440000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_9998 : p4_9998.accept 4 ⟨⟨56320000000,61440000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_9981_10009 : f4_9981_10009.accept 4 ⟨⟨56320000000,61440000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_9981 done_p4_9998 (by decide +kernel)
theorem done_f4_9968_10009 : f4_9968_10009.accept 4 ⟨⟨51200000000,61440000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_9968 done_f4_9981_10009 (by decide +kernel)
theorem done_p4_10013 : p4_10013.accept 4 ⟨⟨51200000000,56320000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10021 : p4_10021.accept 4 ⟨⟨56320000000,61440000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10013_10040 : f4_10013_10040.accept 4 ⟨⟨51200000000,61440000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10013 done_p4_10021 (by decide +kernel)
theorem done_f4_9968_10040 : f4_9968_10040.accept 4 ⟨⟨51200000000,61440000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_9968_10009 done_f4_10013_10040 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
