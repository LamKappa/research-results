import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_4172 : p3_4172.accept 3 ⟨⟨20480000000,25600000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4187 : p3_4187.accept 3 ⟨⟨20480000000,25600000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4172_4198 : f3_4172_4198.accept 3 ⟨⟨20480000000,25600000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4172 done_p3_4187 (by decide +kernel)
theorem done_p3_4203 : p3_4203.accept 3 ⟨⟨25600000000,30720000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4218 : p3_4218.accept 3 ⟨⟨25600000000,30720000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4203_4229 : f3_4203_4229.accept 3 ⟨⟨25600000000,30720000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4203 done_p3_4218 (by decide +kernel)
theorem done_f3_4172_4229 : f3_4172_4229.accept 3 ⟨⟨20480000000,30720000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4172_4198 done_f3_4203_4229 (by decide +kernel)
theorem done_p3_4235 : p3_4235.accept 3 ⟨⟨20480000000,25600000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4250 : p3_4250.accept 3 ⟨⟨20480000000,25600000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4235_4261 : f3_4235_4261.accept 3 ⟨⟨20480000000,25600000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4235 done_p3_4250 (by decide +kernel)
theorem done_p3_4266 : p3_4266.accept 3 ⟨⟨25600000000,30720000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4281 : p3_4281.accept 3 ⟨⟨25600000000,30720000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4266_4292 : f3_4266_4292.accept 3 ⟨⟨25600000000,30720000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4266 done_p3_4281 (by decide +kernel)
theorem done_f3_4235_4292 : f3_4235_4292.accept 3 ⟨⟨20480000000,30720000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4235_4261 done_f3_4266_4292 (by decide +kernel)
theorem done_f3_4172_4292 : f3_4172_4292.accept 3 ⟨⟨20480000000,30720000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_4172_4229 done_f3_4235_4292 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
