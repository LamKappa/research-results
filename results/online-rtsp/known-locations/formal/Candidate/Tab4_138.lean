import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_17789 : p4_17789.accept 4 ⟨⟨107520000000,110080000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17809 : p4_17809.accept 4 ⟨⟨110080000000,112640000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17789_17813 : f4_17789_17813.accept 4 ⟨⟨107520000000,112640000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17789 done_p4_17809 (by decide +kernel)
theorem done_p4_17818 : p4_17818.accept 4 ⟨⟨107520000000,110080000000⟩,⟨179200000000,181760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17827 : p4_17827.accept 4 ⟨⟨107520000000,108800000000⟩,⟨181760000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17834 : p4_17834.accept 4 ⟨⟨108800000000,110080000000⟩,⟨181760000000,183040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17841 : p4_17841.accept 4 ⟨⟨108800000000,109440000000⟩,⟨183040000000,183680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17850 : p4_17850.accept 4 ⟨⟨108800000000,109120000000⟩,⟨183680000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17868 : p4_17868.accept 4 ⟨⟨109120000000,109440000000⟩,⟨183680000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17850_17876 : f4_17850_17876.accept 4 ⟨⟨108800000000,109440000000⟩,⟨183680000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17850 done_p4_17868 (by decide +kernel)
theorem done_f4_17841_17876 : f4_17841_17876.accept 4 ⟨⟨108800000000,109440000000⟩,⟨183040000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17841 done_f4_17850_17876 (by decide +kernel)
theorem done_p4_17879 : p4_17879.accept 4 ⟨⟨109440000000,110080000000⟩,⟨183040000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17841_17889 : f4_17841_17889.accept 4 ⟨⟨108800000000,110080000000⟩,⟨183040000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17841_17876 done_p4_17879 (by decide +kernel)
theorem done_f4_17834_17889 : f4_17834_17889.accept 4 ⟨⟨108800000000,110080000000⟩,⟨181760000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17834 done_f4_17841_17889 (by decide +kernel)
theorem done_f4_17827_17889 : f4_17827_17889.accept 4 ⟨⟨107520000000,110080000000⟩,⟨181760000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17827 done_f4_17834_17889 (by decide +kernel)
theorem done_f4_17818_17889 : f4_17818_17889.accept 4 ⟨⟨107520000000,110080000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17818 done_f4_17827_17889 (by decide +kernel)
theorem done_p4_17894 : p4_17894.accept 4 ⟨⟨110080000000,112640000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17818_17914 : f4_17818_17914.accept 4 ⟨⟨107520000000,112640000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17818_17889 done_p4_17894 (by decide +kernel)
theorem done_f4_17789_17914 : f4_17789_17914.accept 4 ⟨⟨107520000000,112640000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_17789_17813 done_f4_17818_17914 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
