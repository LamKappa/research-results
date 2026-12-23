import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_2362 : p1_2362.accept 1 ⟨⟨10240000000,15360000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2372 : p1_2372.accept 1 ⟨⟨15360000000,20480000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2362_2388 : f1_2362_2388.accept 1 ⟨⟨10240000000,20480000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_2362 done_p1_2372 (by decide +kernel)
theorem done_p1_2392 : p1_2392.accept 1 ⟨⟨10240000000,20480000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2362_2411 : f1_2362_2411.accept 1 ⟨⟨10240000000,20480000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2362_2388 done_p1_2392 (by decide +kernel)
theorem done_p1_2416 : p1_2416.accept 1 ⟨⟨10240000000,20480000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2431 : p1_2431.accept 1 ⟨⟨10240000000,20480000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2416_2442 : f1_2416_2442.accept 1 ⟨⟨10240000000,20480000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2416 done_p1_2431 (by decide +kernel)
theorem done_f1_2362_2442 : f1_2362_2442.accept 1 ⟨⟨10240000000,20480000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_2362_2411 done_f1_2416_2442 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
