import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_17810 : p5_17810.accept 5 ⟨⟨40960000000,46080000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17825 : p5_17825.accept 5 ⟨⟨40960000000,46080000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17810_17836 : f5_17810_17836.accept 5 ⟨⟨40960000000,46080000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17810 done_p5_17825 (by decide +kernel)
theorem done_p5_17841 : p5_17841.accept 5 ⟨⟨46080000000,51200000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17856 : p5_17856.accept 5 ⟨⟨46080000000,51200000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17841_17867 : f5_17841_17867.accept 5 ⟨⟨46080000000,51200000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17841 done_p5_17856 (by decide +kernel)
theorem done_f5_17810_17867 : f5_17810_17867.accept 5 ⟨⟨40960000000,51200000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17810_17836 done_f5_17841_17867 (by decide +kernel)
theorem done_p5_17873 : p5_17873.accept 5 ⟨⟨40960000000,46080000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17888 : p5_17888.accept 5 ⟨⟨40960000000,46080000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17873_17899 : f5_17873_17899.accept 5 ⟨⟨40960000000,46080000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17873 done_p5_17888 (by decide +kernel)
theorem done_p5_17904 : p5_17904.accept 5 ⟨⟨46080000000,51200000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17919 : p5_17919.accept 5 ⟨⟨46080000000,51200000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17904_17930 : f5_17904_17930.accept 5 ⟨⟨46080000000,51200000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17904 done_p5_17919 (by decide +kernel)
theorem done_f5_17873_17930 : f5_17873_17930.accept 5 ⟨⟨40960000000,51200000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17873_17899 done_f5_17904_17930 (by decide +kernel)
theorem done_f5_17810_17930 : f5_17810_17930.accept 5 ⟨⟨40960000000,51200000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17810_17867 done_f5_17873_17930 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
