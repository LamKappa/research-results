import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_4027 : p0_4027.accept 0 ⟨⟨20480000000,25600000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4048 : p0_4048.accept 0 ⟨⟨25600000000,30720000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4027_4055 : f0_4027_4055.accept 0 ⟨⟨20480000000,30720000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4027 done_p0_4048 (by decide +kernel)
theorem done_p0_4059 : p0_4059.accept 0 ⟨⟨20480000000,30720000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4027_4076 : f0_4027_4076.accept 0 ⟨⟨20480000000,30720000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4027_4055 done_p0_4059 (by decide +kernel)
theorem done_p0_4082 : p0_4082.accept 0 ⟨⟨30720000000,35840000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4091 : p0_4091.accept 0 ⟨⟨35840000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4082_4108 : f0_4082_4108.accept 0 ⟨⟨30720000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_4082 done_p0_4091 (by decide +kernel)
theorem done_p0_4112 : p0_4112.accept 0 ⟨⟨30720000000,40960000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4082_4127 : f0_4082_4127.accept 0 ⟨⟨30720000000,40960000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4082_4108 done_p0_4112 (by decide +kernel)
theorem done_f0_4027_4127 : f0_4027_4127.accept 0 ⟨⟨20480000000,40960000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4027_4076 done_f0_4082_4127 (by decide +kernel)
theorem done_p0_4134 : p0_4134.accept 0 ⟨⟨20480000000,30720000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4152 : p0_4152.accept 0 ⟨⟨20480000000,30720000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4134_4163 : f0_4134_4163.accept 0 ⟨⟨20480000000,30720000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4134 done_p0_4152 (by decide +kernel)
theorem done_p0_4168 : p0_4168.accept 0 ⟨⟨30720000000,40960000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_4185 : p0_4185.accept 0 ⟨⟨30720000000,40960000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_4168_4196 : f0_4168_4196.accept 0 ⟨⟨30720000000,40960000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_4168 done_p0_4185 (by decide +kernel)
theorem done_f0_4134_4196 : f0_4134_4196.accept 0 ⟨⟨20480000000,40960000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_4134_4163 done_f0_4168_4196 (by decide +kernel)
theorem done_f0_4027_4196 : f0_4027_4196.accept 0 ⟨⟨20480000000,40960000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_4027_4127 done_f0_4134_4196 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
