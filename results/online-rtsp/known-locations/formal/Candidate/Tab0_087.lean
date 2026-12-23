import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9249 : p0_9249.accept 0 ⟨⟨162560000000,162880000000⟩,⟨1920000000,2080000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9262 : p0_9262.accept 0 ⟨⟨162560000000,162880000000⟩,⟨2080000000,2240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9249_9279 : f0_9249_9279.accept 0 ⟨⟨162560000000,162880000000⟩,⟨1920000000,2240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9249 done_p0_9262 (by decide +kernel)
theorem done_p0_9280 : p0_9280.accept 0 ⟨⟨162880000000,163200000000⟩,⟨1920000000,2240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9249_9280 : f0_9249_9280.accept 0 ⟨⟨162560000000,163200000000⟩,⟨1920000000,2240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9249_9279 done_p0_9280 (by decide +kernel)
theorem done_p0_9286 : p0_9286.accept 0 ⟨⟨162560000000,162720000000⟩,⟨2240000000,2400000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9294 : p0_9294.accept 0 ⟨⟨162720000000,162880000000⟩,⟨2240000000,2400000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9286_9313 : f0_9286_9313.accept 0 ⟨⟨162560000000,162880000000⟩,⟨2240000000,2400000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9286 done_p0_9294 (by decide +kernel)
theorem done_p0_9317 : p0_9317.accept 0 ⟨⟨162560000000,162880000000⟩,⟨2400000000,2560000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9286_9324 : f0_9286_9324.accept 0 ⟨⟨162560000000,162880000000⟩,⟨2240000000,2560000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9286_9313 done_p0_9317 (by decide +kernel)
theorem done_p0_9325 : p0_9325.accept 0 ⟨⟨162880000000,163200000000⟩,⟨2240000000,2560000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9286_9325 : f0_9286_9325.accept 0 ⟨⟨162560000000,163200000000⟩,⟨2240000000,2560000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9286_9324 done_p0_9325 (by decide +kernel)
theorem done_f0_9249_9325 : f0_9249_9325.accept 0 ⟨⟨162560000000,163200000000⟩,⟨1920000000,2560000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9249_9280 done_f0_9286_9325 (by decide +kernel)
theorem done_p0_9326 : p0_9326.accept 0 ⟨⟨163200000000,163840000000⟩,⟨1920000000,2560000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9249_9326 : f0_9249_9326.accept 0 ⟨⟨162560000000,163840000000⟩,⟨1920000000,2560000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9249_9325 done_p0_9326 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
