import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9134 : p0_9134.accept 0 ⟨⟨162560000000,162880000000⟩,⟨1280000000,1600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9137 : p0_9137.accept 0 ⟨⟨162880000000,163200000000⟩,⟨1280000000,1440000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9158 : p0_9158.accept 0 ⟨⟨162880000000,163040000000⟩,⟨1440000000,1600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9163 : p0_9163.accept 0 ⟨⟨163040000000,163200000000⟩,⟨1440000000,1520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9182 : p0_9182.accept 0 ⟨⟨163040000000,163200000000⟩,⟨1520000000,1600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9163_9191 : f0_9163_9191.accept 0 ⟨⟨163040000000,163200000000⟩,⟨1440000000,1600000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9163 done_p0_9182 (by decide +kernel)
theorem done_f0_9158_9191 : f0_9158_9191.accept 0 ⟨⟨162880000000,163200000000⟩,⟨1440000000,1600000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9158 done_f0_9163_9191 (by decide +kernel)
theorem done_f0_9137_9191 : f0_9137_9191.accept 0 ⟨⟨162880000000,163200000000⟩,⟨1280000000,1600000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9137 done_f0_9158_9191 (by decide +kernel)
theorem done_f0_9134_9191 : f0_9134_9191.accept 0 ⟨⟨162560000000,163200000000⟩,⟨1280000000,1600000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9134 done_f0_9137_9191 (by decide +kernel)
theorem done_p0_9193 : p0_9193.accept 0 ⟨⟨162560000000,162880000000⟩,⟨1600000000,1920000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9198 : p0_9198.accept 0 ⟨⟨162880000000,163200000000⟩,⟨1600000000,1760000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9220 : p0_9220.accept 0 ⟨⟨162880000000,163200000000⟩,⟨1760000000,1920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9198_9242 : f0_9198_9242.accept 0 ⟨⟨162880000000,163200000000⟩,⟨1600000000,1920000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9198 done_p0_9220 (by decide +kernel)
theorem done_f0_9193_9242 : f0_9193_9242.accept 0 ⟨⟨162560000000,163200000000⟩,⟨1600000000,1920000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9193 done_f0_9198_9242 (by decide +kernel)
theorem done_f0_9134_9242 : f0_9134_9242.accept 0 ⟨⟨162560000000,163200000000⟩,⟨1280000000,1920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9134_9191 done_f0_9193_9242 (by decide +kernel)
theorem done_p0_9243 : p0_9243.accept 0 ⟨⟨163200000000,163840000000⟩,⟨1280000000,1920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9134_9243 : f0_9134_9243.accept 0 ⟨⟨162560000000,163840000000⟩,⟨1280000000,1920000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9134_9242 done_p0_9243 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
