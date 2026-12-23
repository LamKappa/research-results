import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_1167 : p5_1167.accept 5 ⟨⟨15360000000,17920000000⟩,⟨5120000000,6400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1182 : p5_1182.accept 5 ⟨⟨15360000000,17920000000⟩,⟨6400000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1167_1193 : f5_1167_1193.accept 5 ⟨⟨15360000000,17920000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1167 done_p5_1182 (by decide +kernel)
theorem done_p5_1197 : p5_1197.accept 5 ⟨⟨17920000000,20480000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1167_1206 : f5_1167_1206.accept 5 ⟨⟨15360000000,20480000000⟩,⟨5120000000,7680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1167_1193 done_p5_1197 (by decide +kernel)
theorem done_p5_1212 : p5_1212.accept 5 ⟨⟨15360000000,17920000000⟩,⟨7680000000,8960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1227 : p5_1227.accept 5 ⟨⟨15360000000,17920000000⟩,⟨8960000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1212_1238 : f5_1212_1238.accept 5 ⟨⟨15360000000,17920000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1212 done_p5_1227 (by decide +kernel)
theorem done_p5_1243 : p5_1243.accept 5 ⟨⟨17920000000,20480000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1212_1261 : f5_1212_1261.accept 5 ⟨⟨15360000000,20480000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1212_1238 done_p5_1243 (by decide +kernel)
theorem done_f5_1167_1261 : f5_1167_1261.accept 5 ⟨⟨15360000000,20480000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_1167_1206 done_f5_1212_1261 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
