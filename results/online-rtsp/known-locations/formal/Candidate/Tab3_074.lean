import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_9607 : p3_9607.accept 3 ⟨⟨40960000000,43520000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9619 : p3_9619.accept 3 ⟨⟨43520000000,46080000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9607_9638 : f3_9607_9638.accept 3 ⟨⟨40960000000,46080000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9607 done_p3_9619 (by decide +kernel)
theorem done_p3_9643 : p3_9643.accept 3 ⟨⟨40960000000,43520000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9658 : p3_9658.accept 3 ⟨⟨43520000000,46080000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9643_9669 : f3_9643_9669.accept 3 ⟨⟨40960000000,46080000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9643 done_p3_9658 (by decide +kernel)
theorem done_f3_9607_9669 : f3_9607_9669.accept 3 ⟨⟨40960000000,46080000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9607_9638 done_f3_9643_9669 (by decide +kernel)
theorem done_p3_9676 : p3_9676.accept 3 ⟨⟨46080000000,48640000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9689 : p3_9689.accept 3 ⟨⟨46080000000,48640000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9676_9700 : f3_9676_9700.accept 3 ⟨⟨46080000000,48640000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_9676 done_p3_9689 (by decide +kernel)
theorem done_p3_9705 : p3_9705.accept 3 ⟨⟨48640000000,51200000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9676_9727 : f3_9676_9727.accept 3 ⟨⟨46080000000,51200000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9676_9700 done_p3_9705 (by decide +kernel)
theorem done_p3_9733 : p3_9733.accept 3 ⟨⟨46080000000,48640000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_9757 : p3_9757.accept 3 ⟨⟨48640000000,51200000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_9733_9772 : f3_9733_9772.accept 3 ⟨⟨46080000000,51200000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_9733 done_p3_9757 (by decide +kernel)
theorem done_f3_9676_9772 : f3_9676_9772.accept 3 ⟨⟨46080000000,51200000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_9676_9727 done_f3_9733_9772 (by decide +kernel)
theorem done_f3_9607_9772 : f3_9607_9772.accept 3 ⟨⟨40960000000,51200000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_9607_9669 done_f3_9676_9772 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
