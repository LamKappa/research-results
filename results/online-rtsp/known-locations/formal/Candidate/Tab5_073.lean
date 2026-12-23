import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_9198 : p5_9198.accept 5 ⟨⟨20480000000,25600000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9213 : p5_9213.accept 5 ⟨⟨20480000000,25600000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9198_9224 : f5_9198_9224.accept 5 ⟨⟨20480000000,25600000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9198 done_p5_9213 (by decide +kernel)
theorem done_p5_9229 : p5_9229.accept 5 ⟨⟨25600000000,30720000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9244 : p5_9244.accept 5 ⟨⟨25600000000,30720000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9229_9255 : f5_9229_9255.accept 5 ⟨⟨25600000000,30720000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9229 done_p5_9244 (by decide +kernel)
theorem done_f5_9198_9255 : f5_9198_9255.accept 5 ⟨⟨20480000000,30720000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9198_9224 done_f5_9229_9255 (by decide +kernel)
theorem done_p5_9261 : p5_9261.accept 5 ⟨⟨20480000000,25600000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9276 : p5_9276.accept 5 ⟨⟨20480000000,25600000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9261_9287 : f5_9261_9287.accept 5 ⟨⟨20480000000,25600000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9261 done_p5_9276 (by decide +kernel)
theorem done_p5_9292 : p5_9292.accept 5 ⟨⟨25600000000,30720000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9307 : p5_9307.accept 5 ⟨⟨25600000000,30720000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9292_9318 : f5_9292_9318.accept 5 ⟨⟨25600000000,30720000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9292 done_p5_9307 (by decide +kernel)
theorem done_f5_9261_9318 : f5_9261_9318.accept 5 ⟨⟨20480000000,30720000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9261_9287 done_f5_9292_9318 (by decide +kernel)
theorem done_f5_9198_9318 : f5_9198_9318.accept 5 ⟨⟨20480000000,30720000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_9198_9255 done_f5_9261_9318 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
