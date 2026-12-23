import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_3555 : p4_3555.accept 4 ⟨⟨40960000000,46080000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3576 : p4_3576.accept 4 ⟨⟨40960000000,43520000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3586 : p4_3586.accept 4 ⟨⟨43520000000,46080000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3576_3601 : f4_3576_3601.accept 4 ⟨⟨40960000000,46080000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_3576 done_p4_3586 (by decide +kernel)
theorem done_f4_3555_3601 : f4_3555_3601.accept 4 ⟨⟨40960000000,46080000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3555 done_f4_3576_3601 (by decide +kernel)
theorem done_p4_3606 : p4_3606.accept 4 ⟨⟨46080000000,51200000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_3621 : p4_3621.accept 4 ⟨⟨46080000000,51200000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_3606_3632 : f4_3606_3632.accept 4 ⟨⟨46080000000,51200000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_3606 done_p4_3621 (by decide +kernel)
theorem done_f4_3555_3632 : f4_3555_3632.accept 4 ⟨⟨40960000000,51200000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_3555_3601 done_f4_3606_3632 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
