import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_6923 : p3_6923.accept 3 ⟨⟨51200000000,56320000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6944 : p3_6944.accept 3 ⟨⟨56320000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6923_6959 : f3_6923_6959.accept 3 ⟨⟨51200000000,61440000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6923 done_p3_6944 (by decide +kernel)
theorem done_p3_6965 : p3_6965.accept 3 ⟨⟨51200000000,56320000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6982 : p3_6982.accept 3 ⟨⟨51200000000,53760000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7008 : p3_7008.accept 3 ⟨⟨53760000000,56320000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6982_7023 : f3_6982_7023.accept 3 ⟨⟨51200000000,56320000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6982 done_p3_7008 (by decide +kernel)
theorem done_f3_6965_7023 : f3_6965_7023.accept 3 ⟨⟨51200000000,56320000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6965 done_f3_6982_7023 (by decide +kernel)
theorem done_p3_7028 : p3_7028.accept 3 ⟨⟨56320000000,61440000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7048 : p3_7048.accept 3 ⟨⟨56320000000,58880000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7063 : p3_7063.accept 3 ⟨⟨58880000000,61440000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7048_7080 : f3_7048_7080.accept 3 ⟨⟨56320000000,61440000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7048 done_p3_7063 (by decide +kernel)
theorem done_f3_7028_7080 : f3_7028_7080.accept 3 ⟨⟨56320000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7028 done_f3_7048_7080 (by decide +kernel)
theorem done_f3_6965_7080 : f3_6965_7080.accept 3 ⟨⟨51200000000,61440000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6965_7023 done_f3_7028_7080 (by decide +kernel)
theorem done_f3_6923_7080 : f3_6923_7080.accept 3 ⟨⟨51200000000,61440000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6923_6959 done_f3_6965_7080 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
