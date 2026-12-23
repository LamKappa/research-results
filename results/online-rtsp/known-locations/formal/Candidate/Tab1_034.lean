import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_4007 : p1_4007.accept 1 ⟨⟨38400000000,39040000000⟩,⟨40960000000,41600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4018 : p1_4018.accept 1 ⟨⟨38400000000,39040000000⟩,⟨41600000000,42240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4007_4040 : f1_4007_4040.accept 1 ⟨⟨38400000000,39040000000⟩,⟨40960000000,42240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4007 done_p1_4018 (by decide +kernel)
theorem done_p1_4042 : p1_4042.accept 1 ⟨⟨39040000000,39680000000⟩,⟨40960000000,42240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4007_4049 : f1_4007_4049.accept 1 ⟨⟨38400000000,39680000000⟩,⟨40960000000,42240000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4007_4040 done_p1_4042 (by decide +kernel)
theorem done_p1_4051 : p1_4051.accept 1 ⟨⟨38400000000,39040000000⟩,⟨42240000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4058 : p1_4058.accept 1 ⟨⟨39040000000,39360000000⟩,⟨42240000000,42880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4077 : p1_4077.accept 1 ⟨⟨39360000000,39680000000⟩,⟨42240000000,42880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4058_4091 : f1_4058_4091.accept 1 ⟨⟨39040000000,39680000000⟩,⟨42240000000,42880000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_4058 done_p1_4077 (by decide +kernel)
theorem done_p1_4092 : p1_4092.accept 1 ⟨⟨39040000000,39680000000⟩,⟨42880000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4058_4092 : f1_4058_4092.accept 1 ⟨⟨39040000000,39680000000⟩,⟨42240000000,43520000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4058_4091 done_p1_4092 (by decide +kernel)
theorem done_f1_4051_4092 : f1_4051_4092.accept 1 ⟨⟨38400000000,39680000000⟩,⟨42240000000,43520000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_4051 done_f1_4058_4092 (by decide +kernel)
theorem done_f1_4007_4092 : f1_4007_4092.accept 1 ⟨⟨38400000000,39680000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4007_4049 done_f1_4051_4092 (by decide +kernel)
theorem done_p1_4095 : p1_4095.accept 1 ⟨⟨39680000000,40960000000⟩,⟨40960000000,42240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4100 : p1_4100.accept 1 ⟨⟨39680000000,40320000000⟩,⟨42240000000,42880000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4107 : p1_4107.accept 1 ⟨⟨39680000000,40000000000⟩,⟨42880000000,43200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4120 : p1_4120.accept 1 ⟨⟨39680000000,40000000000⟩,⟨43200000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4107_4131 : f1_4107_4131.accept 1 ⟨⟨39680000000,40000000000⟩,⟨42880000000,43520000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4107 done_p1_4120 (by decide +kernel)
theorem done_p1_4133 : p1_4133.accept 1 ⟨⟨40000000000,40320000000⟩,⟨42880000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4107_4148 : f1_4107_4148.accept 1 ⟨⟨39680000000,40320000000⟩,⟨42880000000,43520000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4107_4131 done_p1_4133 (by decide +kernel)
theorem done_f1_4100_4148 : f1_4100_4148.accept 1 ⟨⟨39680000000,40320000000⟩,⟨42240000000,43520000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4100 done_f1_4107_4148 (by decide +kernel)
theorem done_p1_4150 : p1_4150.accept 1 ⟨⟨40320000000,40960000000⟩,⟨42240000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4100_4153 : f1_4100_4153.accept 1 ⟨⟨39680000000,40960000000⟩,⟨42240000000,43520000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4100_4148 done_p1_4150 (by decide +kernel)
theorem done_f1_4095_4153 : f1_4095_4153.accept 1 ⟨⟨39680000000,40960000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4095 done_f1_4100_4153 (by decide +kernel)
theorem done_f1_4007_4153 : f1_4007_4153.accept 1 ⟨⟨38400000000,40960000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4007_4092 done_f1_4095_4153 (by decide +kernel)
theorem done_p1_4157 : p1_4157.accept 1 ⟨⟨38400000000,40960000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4007_4168 : f1_4007_4168.accept 1 ⟨⟨38400000000,40960000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4007_4153 done_p1_4157 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
