import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_2229 : p3_2229.accept 3 ⟨⟨20480000000,30720000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2244 : p3_2244.accept 3 ⟨⟨20480000000,30720000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2229_2255 : f3_2229_2255.accept 3 ⟨⟨20480000000,30720000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2229 done_p3_2244 (by decide +kernel)
theorem done_p3_2260 : p3_2260.accept 3 ⟨⟨30720000000,40960000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2275 : p3_2275.accept 3 ⟨⟨30720000000,40960000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2260_2286 : f3_2260_2286.accept 3 ⟨⟨30720000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2260 done_p3_2275 (by decide +kernel)
theorem done_f3_2229_2286 : f3_2229_2286.accept 3 ⟨⟨20480000000,40960000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2229_2255 done_f3_2260_2286 (by decide +kernel)
theorem done_p3_2292 : p3_2292.accept 3 ⟨⟨20480000000,25600000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2317 : p3_2317.accept 3 ⟨⟨25600000000,30720000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2292_2326 : f3_2292_2326.accept 3 ⟨⟨20480000000,30720000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2292 done_p3_2317 (by decide +kernel)
theorem done_p3_2330 : p3_2330.accept 3 ⟨⟨30720000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2292_2341 : f3_2292_2341.accept 3 ⟨⟨20480000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_2292_2326 done_p3_2330 (by decide +kernel)
theorem done_f3_2229_2341 : f3_2229_2341.accept 3 ⟨⟨20480000000,40960000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2229_2286 done_f3_2292_2341 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
