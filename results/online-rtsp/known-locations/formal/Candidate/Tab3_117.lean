import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_15139 : p3_15139.accept 3 ⟨⟨122880000000,128000000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15145 : p3_15145.accept 3 ⟨⟨128000000000,133120000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15170 : p3_15170.accept 3 ⟨⟨128000000000,130560000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15181 : p3_15181.accept 3 ⟨⟨130560000000,133120000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15170_15197 : f3_15170_15197.accept 3 ⟨⟨128000000000,133120000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15170 done_p3_15181 (by decide +kernel)
theorem done_f3_15145_15197 : f3_15145_15197.accept 3 ⟨⟨128000000000,133120000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15145 done_f3_15170_15197 (by decide +kernel)
theorem done_f3_15139_15197 : f3_15139_15197.accept 3 ⟨⟨122880000000,133120000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15139 done_f3_15145_15197 (by decide +kernel)
theorem done_p3_15201 : p3_15201.accept 3 ⟨⟨122880000000,128000000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15230 : p3_15230.accept 3 ⟨⟨128000000000,133120000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_15249 : p3_15249.accept 3 ⟨⟨128000000000,133120000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_15230_15254 : f3_15230_15254.accept 3 ⟨⟨128000000000,133120000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_15230 done_p3_15249 (by decide +kernel)
theorem done_f3_15201_15254 : f3_15201_15254.accept 3 ⟨⟨122880000000,133120000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_15201 done_f3_15230_15254 (by decide +kernel)
theorem done_f3_15139_15254 : f3_15139_15254.accept 3 ⟨⟨122880000000,133120000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_15139_15197 done_f3_15201_15254 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
