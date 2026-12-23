import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_3869 : p0_3869.accept 0 ⟨⟨20480000000,25600000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3886 : p0_3886.accept 0 ⟨⟨25600000000,30720000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3869_3903 : f0_3869_3903.accept 0 ⟨⟨20480000000,30720000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3869 done_p0_3886 (by decide +kernel)
theorem done_p0_3909 : p0_3909.accept 0 ⟨⟨20480000000,25600000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3935 : p0_3935.accept 0 ⟨⟨25600000000,30720000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3909_3946 : f0_3909_3946.accept 0 ⟨⟨20480000000,30720000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3909 done_p0_3935 (by decide +kernel)
theorem done_f0_3869_3946 : f0_3869_3946.accept 0 ⟨⟨20480000000,30720000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3869_3903 done_f0_3909_3946 (by decide +kernel)
theorem done_p0_3952 : p0_3952.accept 0 ⟨⟨30720000000,35840000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3974 : p0_3974.accept 0 ⟨⟨35840000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3952_3988 : f0_3952_3988.accept 0 ⟨⟨30720000000,40960000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3952 done_p0_3974 (by decide +kernel)
theorem done_p0_3992 : p0_3992.accept 0 ⟨⟨30720000000,35840000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4003 : p0_4003.accept 0 ⟨⟨35840000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3992_4019 : f0_3992_4019.accept 0 ⟨⟨30720000000,40960000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3992 done_p0_4003 (by decide +kernel)
theorem done_f0_3952_4019 : f0_3952_4019.accept 0 ⟨⟨30720000000,40960000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3952_3988 done_f0_3992_4019 (by decide +kernel)
theorem done_f0_3869_4019 : f0_3869_4019.accept 0 ⟨⟨20480000000,40960000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3869_3946 done_f0_3952_4019 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
