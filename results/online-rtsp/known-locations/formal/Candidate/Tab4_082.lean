import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_10761 : p4_10761.accept 4 ⟨⟨40960000000,51200000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10782 : p4_10782.accept 4 ⟨⟨40960000000,51200000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10761_10793 : f4_10761_10793.accept 4 ⟨⟨40960000000,51200000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10761 done_p4_10782 (by decide +kernel)
theorem done_p4_10800 : p4_10800.accept 4 ⟨⟨51200000000,56320000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10821 : p4_10821.accept 4 ⟨⟨56320000000,61440000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10800_10827 : f4_10800_10827.accept 4 ⟨⟨51200000000,61440000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10800 done_p4_10821 (by decide +kernel)
theorem done_p4_10833 : p4_10833.accept 4 ⟨⟨51200000000,56320000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10849 : p4_10849.accept 4 ⟨⟨56320000000,61440000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10833_10856 : f4_10833_10856.accept 4 ⟨⟨51200000000,61440000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10833 done_p4_10849 (by decide +kernel)
theorem done_f4_10800_10856 : f4_10800_10856.accept 4 ⟨⟨51200000000,61440000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_10800_10827 done_f4_10833_10856 (by decide +kernel)
theorem done_f4_10761_10856 : f4_10761_10856.accept 4 ⟨⟨40960000000,61440000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_10761_10793 done_f4_10800_10856 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
