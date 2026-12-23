import Candidate.Sheet5_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_18811 : p5_18811.accept 5 ⟨⟨40960000000,46080000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18825 : p5_18825.accept 5 ⟨⟨40960000000,46080000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18811_18836 : f5_18811_18836.accept 5 ⟨⟨40960000000,46080000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18811 done_p5_18825 (by decide +kernel)
theorem done_p5_18841 : p5_18841.accept 5 ⟨⟨46080000000,51200000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18856 : p5_18856.accept 5 ⟨⟨46080000000,51200000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18841_18867 : f5_18841_18867.accept 5 ⟨⟨46080000000,51200000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_18841 done_p5_18856 (by decide +kernel)
theorem done_f5_18811_18867 : f5_18811_18867.accept 5 ⟨⟨40960000000,51200000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_18811_18836 done_f5_18841_18867 (by decide +kernel)
theorem done_p5_18873 : p5_18873.accept 5 ⟨⟨40960000000,46080000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_18889 : p5_18889.accept 5 ⟨⟨46080000000,51200000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_18873_18902 : f5_18873_18902.accept 5 ⟨⟨40960000000,51200000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_18873 done_p5_18889 (by decide +kernel)
theorem done_f5_18811_18902 : f5_18811_18902.accept 5 ⟨⟨40960000000,51200000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_18811_18867 done_f5_18873_18902 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
