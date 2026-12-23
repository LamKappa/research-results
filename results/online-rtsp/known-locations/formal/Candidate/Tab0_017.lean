import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_2141 : p0_2141.accept 0 ⟨⟨20480000000,25600000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2157 : p0_2157.accept 0 ⟨⟨20480000000,23040000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2181 : p0_2181.accept 0 ⟨⟨23040000000,25600000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2157_2193 : f0_2157_2193.accept 0 ⟨⟨20480000000,25600000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_2157 done_p0_2181 (by decide +kernel)
theorem done_f0_2141_2193 : f0_2141_2193.accept 0 ⟨⟨20480000000,25600000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2141 done_f0_2157_2193 (by decide +kernel)
theorem done_p0_2198 : p0_2198.accept 0 ⟨⟨25600000000,30720000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2211 : p0_2211.accept 0 ⟨⟨25600000000,30720000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2198_2224 : f0_2198_2224.accept 0 ⟨⟨25600000000,30720000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2198 done_p0_2211 (by decide +kernel)
theorem done_f0_2141_2224 : f0_2141_2224.accept 0 ⟨⟨20480000000,30720000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2141_2193 done_f0_2198_2224 (by decide +kernel)
theorem done_p0_2229 : p0_2229.accept 0 ⟨⟨30720000000,35840000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2248 : p0_2248.accept 0 ⟨⟨35840000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2229_2259 : f0_2229_2259.accept 0 ⟨⟨30720000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_2229 done_p0_2248 (by decide +kernel)
theorem done_f0_2141_2259 : f0_2141_2259.accept 0 ⟨⟨20480000000,40960000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_2141_2224 done_f0_2229_2259 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
