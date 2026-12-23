import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_24028 : p5_24028.accept 5 ⟨⟨112640000000,117760000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24043 : p5_24043.accept 5 ⟨⟨112640000000,117760000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24028_24054 : f5_24028_24054.accept 5 ⟨⟨112640000000,117760000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24028 done_p5_24043 (by decide +kernel)
theorem done_p5_24059 : p5_24059.accept 5 ⟨⟨117760000000,122880000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24074 : p5_24074.accept 5 ⟨⟨117760000000,122880000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24059_24085 : f5_24059_24085.accept 5 ⟨⟨117760000000,122880000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24059 done_p5_24074 (by decide +kernel)
theorem done_f5_24028_24085 : f5_24028_24085.accept 5 ⟨⟨112640000000,122880000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24028_24054 done_f5_24059_24085 (by decide +kernel)
theorem done_p5_24091 : p5_24091.accept 5 ⟨⟨112640000000,117760000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24106 : p5_24106.accept 5 ⟨⟨112640000000,117760000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24091_24117 : f5_24091_24117.accept 5 ⟨⟨112640000000,117760000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24091 done_p5_24106 (by decide +kernel)
theorem done_p5_24122 : p5_24122.accept 5 ⟨⟨117760000000,122880000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24137 : p5_24137.accept 5 ⟨⟨117760000000,122880000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_24122_24148 : f5_24122_24148.accept 5 ⟨⟨117760000000,122880000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_24122 done_p5_24137 (by decide +kernel)
theorem done_f5_24091_24148 : f5_24091_24148.accept 5 ⟨⟨112640000000,122880000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_24091_24117 done_f5_24122_24148 (by decide +kernel)
theorem done_f5_24028_24148 : f5_24028_24148.accept 5 ⟨⟨112640000000,122880000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_24028_24085 done_f5_24091_24148 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
