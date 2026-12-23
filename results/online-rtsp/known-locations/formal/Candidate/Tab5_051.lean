import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_6299 : p5_6299.accept 5 ⟨⟨35840000000,38400000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6314 : p5_6314.accept 5 ⟨⟨35840000000,38400000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6299_6325 : f5_6299_6325.accept 5 ⟨⟨35840000000,38400000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6299 done_p5_6314 (by decide +kernel)
theorem done_p5_6330 : p5_6330.accept 5 ⟨⟨38400000000,40960000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6345 : p5_6345.accept 5 ⟨⟨38400000000,40960000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6330_6356 : f5_6330_6356.accept 5 ⟨⟨38400000000,40960000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6330 done_p5_6345 (by decide +kernel)
theorem done_f5_6299_6356 : f5_6299_6356.accept 5 ⟨⟨35840000000,40960000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6299_6325 done_f5_6330_6356 (by decide +kernel)
theorem done_p5_6362 : p5_6362.accept 5 ⟨⟨35840000000,38400000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6377 : p5_6377.accept 5 ⟨⟨35840000000,38400000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6362_6388 : f5_6362_6388.accept 5 ⟨⟨35840000000,38400000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6362 done_p5_6377 (by decide +kernel)
theorem done_p5_6393 : p5_6393.accept 5 ⟨⟨38400000000,40960000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6408 : p5_6408.accept 5 ⟨⟨38400000000,40960000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6393_6419 : f5_6393_6419.accept 5 ⟨⟨38400000000,40960000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6393 done_p5_6408 (by decide +kernel)
theorem done_f5_6362_6419 : f5_6362_6419.accept 5 ⟨⟨35840000000,40960000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6362_6388 done_f5_6393_6419 (by decide +kernel)
theorem done_f5_6299_6419 : f5_6299_6419.accept 5 ⟨⟨35840000000,40960000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_6299_6356 done_f5_6362_6419 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
