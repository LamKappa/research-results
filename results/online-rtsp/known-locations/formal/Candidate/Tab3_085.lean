import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_11055 : p3_11055.accept 3 ⟨⟨40960000000,43520000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11068 : p3_11068.accept 3 ⟨⟨43520000000,46080000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11055_11079 : f3_11055_11079.accept 3 ⟨⟨40960000000,46080000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_11055 done_p3_11068 (by decide +kernel)
theorem done_p3_11084 : p3_11084.accept 3 ⟨⟨40960000000,46080000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11055_11106 : f3_11055_11106.accept 3 ⟨⟨40960000000,46080000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_11055_11079 done_p3_11084 (by decide +kernel)
theorem done_p3_11112 : p3_11112.accept 3 ⟨⟨46080000000,51200000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_11137 : p3_11137.accept 3 ⟨⟨46080000000,51200000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_11112_11155 : f3_11112_11155.accept 3 ⟨⟨46080000000,51200000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_11112 done_p3_11137 (by decide +kernel)
theorem done_f3_11055_11155 : f3_11055_11155.accept 3 ⟨⟨40960000000,51200000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_11055_11106 done_f3_11112_11155 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
