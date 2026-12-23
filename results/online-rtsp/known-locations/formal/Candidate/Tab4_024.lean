import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_3161 : p4_3161.accept 4 ⟨⟨56320000000,57600000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3178 : p4_3178.accept 4 ⟨⟨57600000000,58880000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3161_3195 : f4_3161_3195.accept 4 ⟨⟨56320000000,58880000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3161 done_p4_3178 (by decide +kernel)
theorem done_p4_3201 : p4_3201.accept 4 ⟨⟨56320000000,57600000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3216 : p4_3216.accept 4 ⟨⟨57600000000,58880000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3201_3224 : f4_3201_3224.accept 4 ⟨⟨56320000000,58880000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3201 done_p4_3216 (by decide +kernel)
theorem done_f4_3161_3224 : f4_3161_3224.accept 4 ⟨⟨56320000000,58880000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_3161_3195 done_f4_3201_3224 (by decide +kernel)
theorem done_p4_3229 : p4_3229.accept 4 ⟨⟨58880000000,61440000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3247 : p4_3247.accept 4 ⟨⟨58880000000,61440000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3229_3265 : f4_3229_3265.accept 4 ⟨⟨58880000000,61440000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3229 done_p4_3247 (by decide +kernel)
theorem done_f4_3161_3265 : f4_3161_3265.accept 4 ⟨⟨56320000000,61440000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_3161_3224 done_f4_3229_3265 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
