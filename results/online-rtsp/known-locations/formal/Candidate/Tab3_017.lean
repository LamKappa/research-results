import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_2108 : p3_2108.accept 3 ⟨⟨10240000000,15360000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2124 : p3_2124.accept 3 ⟨⟨15360000000,20480000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2108_2146 : f3_2108_2146.accept 3 ⟨⟨10240000000,20480000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2108 done_p3_2124 (by decide +kernel)
theorem done_p3_2152 : p3_2152.accept 3 ⟨⟨10240000000,15360000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2173 : p3_2173.accept 3 ⟨⟨15360000000,20480000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2152_2177 : f3_2152_2177.accept 3 ⟨⟨10240000000,20480000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_2152 done_p3_2173 (by decide +kernel)
theorem done_f3_2108_2177 : f3_2108_2177.accept 3 ⟨⟨10240000000,20480000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2108_2146 done_f3_2152_2177 (by decide +kernel)
theorem done_p3_2182 : p3_2182.accept 3 ⟨⟨10240000000,20480000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_2201 : p3_2201.accept 3 ⟨⟨10240000000,20480000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_2182_2218 : f3_2182_2218.accept 3 ⟨⟨10240000000,20480000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_2182 done_p3_2201 (by decide +kernel)
theorem done_f3_2108_2218 : f3_2108_2218.accept 3 ⟨⟨10240000000,20480000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_2108_2177 done_f3_2182_2218 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
