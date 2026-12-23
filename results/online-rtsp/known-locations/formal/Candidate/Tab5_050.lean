import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_6172 : p5_6172.accept 5 ⟨⟨30720000000,33280000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6187 : p5_6187.accept 5 ⟨⟨30720000000,33280000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6172_6198 : f5_6172_6198.accept 5 ⟨⟨30720000000,33280000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6172 done_p5_6187 (by decide +kernel)
theorem done_p5_6203 : p5_6203.accept 5 ⟨⟨33280000000,35840000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6218 : p5_6218.accept 5 ⟨⟨33280000000,35840000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6203_6229 : f5_6203_6229.accept 5 ⟨⟨33280000000,35840000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6203 done_p5_6218 (by decide +kernel)
theorem done_f5_6172_6229 : f5_6172_6229.accept 5 ⟨⟨30720000000,35840000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6172_6198 done_f5_6203_6229 (by decide +kernel)
theorem done_p5_6235 : p5_6235.accept 5 ⟨⟨30720000000,33280000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6250 : p5_6250.accept 5 ⟨⟨30720000000,33280000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6235_6261 : f5_6235_6261.accept 5 ⟨⟨30720000000,33280000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6235 done_p5_6250 (by decide +kernel)
theorem done_p5_6266 : p5_6266.accept 5 ⟨⟨33280000000,35840000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6281 : p5_6281.accept 5 ⟨⟨33280000000,35840000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6266_6292 : f5_6266_6292.accept 5 ⟨⟨33280000000,35840000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6266 done_p5_6281 (by decide +kernel)
theorem done_f5_6235_6292 : f5_6235_6292.accept 5 ⟨⟨30720000000,35840000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6235_6261 done_f5_6266_6292 (by decide +kernel)
theorem done_f5_6172_6292 : f5_6172_6292.accept 5 ⟨⟨30720000000,35840000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_6172_6229 done_f5_6235_6292 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
