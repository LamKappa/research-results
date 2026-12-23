import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_20069 : p5_20069.accept 5 ⟨⟨92160000000,97280000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20090 : p5_20090.accept 5 ⟨⟨97280000000,102400000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20069_20103 : f5_20069_20103.accept 5 ⟨⟨92160000000,102400000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_20069 done_p5_20090 (by decide +kernel)
theorem done_p5_20109 : p5_20109.accept 5 ⟨⟨92160000000,97280000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20124 : p5_20124.accept 5 ⟨⟨92160000000,97280000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20109_20135 : f5_20109_20135.accept 5 ⟨⟨92160000000,97280000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20109 done_p5_20124 (by decide +kernel)
theorem done_p5_20140 : p5_20140.accept 5 ⟨⟨97280000000,102400000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_20155 : p5_20155.accept 5 ⟨⟨97280000000,102400000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_20140_20166 : f5_20140_20166.accept 5 ⟨⟨97280000000,102400000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_20140 done_p5_20155 (by decide +kernel)
theorem done_f5_20109_20166 : f5_20109_20166.accept 5 ⟨⟨92160000000,102400000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_20109_20135 done_f5_20140_20166 (by decide +kernel)
theorem done_f5_20069_20166 : f5_20069_20166.accept 5 ⟨⟨92160000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_20069_20103 done_f5_20109_20166 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
