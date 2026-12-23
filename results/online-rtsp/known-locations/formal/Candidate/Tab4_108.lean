import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_14064 : p4_14064.accept 4 ⟨⟨92160000000,97280000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14085 : p4_14085.accept 4 ⟨⟨92160000000,97280000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14064_14105 : f4_14064_14105.accept 4 ⟨⟨92160000000,97280000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14064 done_p4_14085 (by decide +kernel)
theorem done_p4_14110 : p4_14110.accept 4 ⟨⟨97280000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14064_14132 : f4_14064_14132.accept 4 ⟨⟨92160000000,102400000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14064_14105 done_p4_14110 (by decide +kernel)
theorem done_p4_14139 : p4_14139.accept 4 ⟨⟨92160000000,94720000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14154 : p4_14154.accept 4 ⟨⟨94720000000,97280000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14139_14163 : f4_14139_14163.accept 4 ⟨⟨92160000000,97280000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14139 done_p4_14154 (by decide +kernel)
theorem done_p4_14168 : p4_14168.accept 4 ⟨⟨92160000000,94720000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14190 : p4_14190.accept 4 ⟨⟨94720000000,97280000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14168_14194 : f4_14168_14194.accept 4 ⟨⟨92160000000,97280000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14168 done_p4_14190 (by decide +kernel)
theorem done_f4_14139_14194 : f4_14139_14194.accept 4 ⟨⟨92160000000,97280000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14139_14163 done_f4_14168_14194 (by decide +kernel)
theorem done_p4_14199 : p4_14199.accept 4 ⟨⟨97280000000,102400000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14139_14221 : f4_14139_14221.accept 4 ⟨⟨92160000000,102400000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14139_14194 done_p4_14199 (by decide +kernel)
theorem done_f4_14064_14221 : f4_14064_14221.accept 4 ⟨⟨92160000000,102400000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14064_14132 done_f4_14139_14221 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
