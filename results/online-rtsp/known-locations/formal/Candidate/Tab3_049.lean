import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_6292 : p3_6292.accept 3 ⟨⟨20480000000,30720000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6310 : p3_6310.accept 3 ⟨⟨20480000000,30720000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6292_6321 : f3_6292_6321.accept 3 ⟨⟨20480000000,30720000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6292 done_p3_6310 (by decide +kernel)
theorem done_p3_6327 : p3_6327.accept 3 ⟨⟨30720000000,35840000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6342 : p3_6342.accept 3 ⟨⟨35840000000,40960000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6327_6351 : f3_6327_6351.accept 3 ⟨⟨30720000000,40960000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_6327 done_p3_6342 (by decide +kernel)
theorem done_p3_6355 : p3_6355.accept 3 ⟨⟨30720000000,40960000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6327_6366 : f3_6327_6366.accept 3 ⟨⟨30720000000,40960000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6327_6351 done_p3_6355 (by decide +kernel)
theorem done_f3_6292_6366 : f3_6292_6366.accept 3 ⟨⟨20480000000,40960000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6292_6321 done_f3_6327_6366 (by decide +kernel)
theorem done_p3_6372 : p3_6372.accept 3 ⟨⟨20480000000,30720000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6389 : p3_6389.accept 3 ⟨⟨20480000000,30720000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6372_6406 : f3_6372_6406.accept 3 ⟨⟨20480000000,30720000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6372 done_p3_6389 (by decide +kernel)
theorem done_p3_6411 : p3_6411.accept 3 ⟨⟨30720000000,40960000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_6426 : p3_6426.accept 3 ⟨⟨30720000000,40960000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_6411_6437 : f3_6411_6437.accept 3 ⟨⟨30720000000,40960000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_6411 done_p3_6426 (by decide +kernel)
theorem done_f3_6372_6437 : f3_6372_6437.accept 3 ⟨⟨20480000000,40960000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_6372_6406 done_f3_6411_6437 (by decide +kernel)
theorem done_f3_6292_6437 : f3_6292_6437.accept 3 ⟨⟨20480000000,40960000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_6292_6366 done_f3_6372_6437 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
