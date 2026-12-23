import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_1991 : p3_1991.accept 3 ⟨⟨10240000000,15360000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2006 : p3_2006.accept 3 ⟨⟨10240000000,15360000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1991_2017 : f3_1991_2017.accept 3 ⟨⟨10240000000,15360000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1991 done_p3_2006 (by decide +kernel)
theorem done_p3_2022 : p3_2022.accept 3 ⟨⟨15360000000,20480000000⟩,⟨266240000000,271360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2037 : p3_2037.accept 3 ⟨⟨15360000000,20480000000⟩,⟨271360000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2022_2048 : f3_2022_2048.accept 3 ⟨⟨15360000000,20480000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2022 done_p3_2037 (by decide +kernel)
theorem done_f3_1991_2048 : f3_1991_2048.accept 3 ⟨⟨10240000000,20480000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1991_2017 done_f3_2022_2048 (by decide +kernel)
theorem done_p3_2054 : p3_2054.accept 3 ⟨⟨10240000000,15360000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2069 : p3_2069.accept 3 ⟨⟨10240000000,15360000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2054_2080 : f3_2054_2080.accept 3 ⟨⟨10240000000,15360000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2054 done_p3_2069 (by decide +kernel)
theorem done_p3_2085 : p3_2085.accept 3 ⟨⟨15360000000,20480000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2054_2101 : f3_2054_2101.accept 3 ⟨⟨10240000000,20480000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2054_2080 done_p3_2085 (by decide +kernel)
theorem done_f3_1991_2101 : f3_1991_2101.accept 3 ⟨⟨10240000000,20480000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1991_2048 done_f3_2054_2101 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
