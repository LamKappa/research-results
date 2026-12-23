import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_9249 : p3_9249.accept 3 ⟨⟨51200000000,53760000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9262 : p3_9262.accept 3 ⟨⟨51200000000,53760000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9249_9273 : f3_9249_9273.accept 3 ⟨⟨51200000000,53760000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9249 done_p3_9262 (by decide +kernel)
theorem done_p3_9278 : p3_9278.accept 3 ⟨⟨53760000000,56320000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9249_9296 : f3_9249_9296.accept 3 ⟨⟨51200000000,56320000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9249_9273 done_p3_9278 (by decide +kernel)
theorem done_p3_9301 : p3_9301.accept 3 ⟨⟨51200000000,53760000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9323 : p3_9323.accept 3 ⟨⟨53760000000,56320000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9301_9343 : f3_9301_9343.accept 3 ⟨⟨51200000000,56320000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9301 done_p3_9323 (by decide +kernel)
theorem done_f3_9249_9343 : f3_9249_9343.accept 3 ⟨⟨51200000000,56320000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9249_9296 done_f3_9301_9343 (by decide +kernel)
theorem done_p3_9349 : p3_9349.accept 3 ⟨⟨56320000000,58880000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9370 : p3_9370.accept 3 ⟨⟨58880000000,61440000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9349_9381 : f3_9349_9381.accept 3 ⟨⟨56320000000,61440000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9349 done_p3_9370 (by decide +kernel)
theorem done_p3_9386 : p3_9386.accept 3 ⟨⟨56320000000,58880000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9405 : p3_9405.accept 3 ⟨⟨58880000000,61440000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9386_9418 : f3_9386_9418.accept 3 ⟨⟨56320000000,61440000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9386 done_p3_9405 (by decide +kernel)
theorem done_f3_9349_9418 : f3_9349_9418.accept 3 ⟨⟨56320000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9349_9381 done_f3_9386_9418 (by decide +kernel)
theorem done_f3_9249_9418 : f3_9249_9418.accept 3 ⟨⟨51200000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9249_9343 done_f3_9349_9418 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
