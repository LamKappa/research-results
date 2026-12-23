import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_6124 : p1_6124.accept 1 ⟨⟨40960000000,46080000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6145 : p1_6145.accept 1 ⟨⟨46080000000,51200000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6124_6156 : f1_6124_6156.accept 1 ⟨⟨40960000000,51200000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6124 done_p1_6145 (by decide +kernel)
theorem done_p1_6161 : p1_6161.accept 1 ⟨⟨40960000000,46080000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6184 : p1_6184.accept 1 ⟨⟨46080000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6161_6197 : f1_6161_6197.accept 1 ⟨⟨40960000000,51200000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_6161 done_p1_6184 (by decide +kernel)
theorem done_f1_6124_6197 : f1_6124_6197.accept 1 ⟨⟨40960000000,51200000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_6124_6156 done_f1_6161_6197 (by decide +kernel)
theorem done_p1_6202 : p1_6202.accept 1 ⟨⟨51200000000,61440000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_6225 : p1_6225.accept 1 ⟨⟨51200000000,61440000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_6202_6238 : f1_6202_6238.accept 1 ⟨⟨51200000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_6202 done_p1_6225 (by decide +kernel)
theorem done_f1_6124_6238 : f1_6124_6238.accept 1 ⟨⟨40960000000,61440000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_6124_6197 done_f1_6202_6238 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
