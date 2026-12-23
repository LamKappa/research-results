import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_19312 : p4_19312.accept 4 ⟨⟨92160000000,94720000000⟩,⟨215040000000,217600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19327 : p4_19327.accept 4 ⟨⟨92160000000,94720000000⟩,⟨217600000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19312_19340 : f4_19312_19340.accept 4 ⟨⟨92160000000,94720000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19312 done_p4_19327 (by decide +kernel)
theorem done_p4_19344 : p4_19344.accept 4 ⟨⟨94720000000,97280000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19312_19363 : f4_19312_19363.accept 4 ⟨⟨92160000000,97280000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19312_19340 done_p4_19344 (by decide +kernel)
theorem done_p4_19369 : p4_19369.accept 4 ⟨⟨92160000000,94720000000⟩,⟨220160000000,222720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19382 : p4_19382.accept 4 ⟨⟨92160000000,94720000000⟩,⟨222720000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19369_19393 : f4_19369_19393.accept 4 ⟨⟨92160000000,94720000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19369 done_p4_19382 (by decide +kernel)
theorem done_p4_19398 : p4_19398.accept 4 ⟨⟨94720000000,97280000000⟩,⟨220160000000,222720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_19413 : p4_19413.accept 4 ⟨⟨94720000000,97280000000⟩,⟨222720000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_19398_19424 : f4_19398_19424.accept 4 ⟨⟨94720000000,97280000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_19398 done_p4_19413 (by decide +kernel)
theorem done_f4_19369_19424 : f4_19369_19424.accept 4 ⟨⟨92160000000,97280000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_19369_19393 done_f4_19398_19424 (by decide +kernel)
theorem done_f4_19312_19424 : f4_19312_19424.accept 4 ⟨⟨92160000000,97280000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_19312_19363 done_f4_19369_19424 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
