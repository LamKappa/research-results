import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_13832 : p3_13832.accept 3 ⟨⟨40960000000,46080000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13847 : p3_13847.accept 3 ⟨⟨40960000000,46080000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13832_13858 : f3_13832_13858.accept 3 ⟨⟨40960000000,46080000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13832 done_p3_13847 (by decide +kernel)
theorem done_p3_13863 : p3_13863.accept 3 ⟨⟨46080000000,51200000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13878 : p3_13878.accept 3 ⟨⟨46080000000,51200000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13863_13887 : f3_13863_13887.accept 3 ⟨⟨46080000000,51200000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13863 done_p3_13878 (by decide +kernel)
theorem done_f3_13832_13887 : f3_13832_13887.accept 3 ⟨⟨40960000000,51200000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13832_13858 done_f3_13863_13887 (by decide +kernel)
theorem done_p3_13893 : p3_13893.accept 3 ⟨⟨40960000000,46080000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13908 : p3_13908.accept 3 ⟨⟨40960000000,46080000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13893_13919 : f3_13893_13919.accept 3 ⟨⟨40960000000,46080000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13893 done_p3_13908 (by decide +kernel)
theorem done_p3_13924 : p3_13924.accept 3 ⟨⟨46080000000,51200000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13893_13944 : f3_13893_13944.accept 3 ⟨⟨40960000000,51200000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13893_13919 done_p3_13924 (by decide +kernel)
theorem done_f3_13832_13944 : f3_13832_13944.accept 3 ⟨⟨40960000000,51200000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13832_13887 done_f3_13893_13944 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
