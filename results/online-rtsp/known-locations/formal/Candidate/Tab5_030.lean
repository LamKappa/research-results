import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_3800 : p5_3800.accept 5 ⟨⟨10240000000,15360000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3815 : p5_3815.accept 5 ⟨⟨10240000000,15360000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3800_3826 : f5_3800_3826.accept 5 ⟨⟨10240000000,15360000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3800 done_p5_3815 (by decide +kernel)
theorem done_p5_3831 : p5_3831.accept 5 ⟨⟨15360000000,20480000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3846 : p5_3846.accept 5 ⟨⟨15360000000,20480000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3831_3857 : f5_3831_3857.accept 5 ⟨⟨15360000000,20480000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3831 done_p5_3846 (by decide +kernel)
theorem done_f5_3800_3857 : f5_3800_3857.accept 5 ⟨⟨10240000000,20480000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3800_3826 done_f5_3831_3857 (by decide +kernel)
theorem done_p5_3863 : p5_3863.accept 5 ⟨⟨10240000000,15360000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3878 : p5_3878.accept 5 ⟨⟨10240000000,15360000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3863_3889 : f5_3863_3889.accept 5 ⟨⟨10240000000,15360000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3863 done_p5_3878 (by decide +kernel)
theorem done_p5_3894 : p5_3894.accept 5 ⟨⟨15360000000,20480000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3909 : p5_3909.accept 5 ⟨⟨15360000000,20480000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3894_3920 : f5_3894_3920.accept 5 ⟨⟨15360000000,20480000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3894 done_p5_3909 (by decide +kernel)
theorem done_f5_3863_3920 : f5_3863_3920.accept 5 ⟨⟨10240000000,20480000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3863_3889 done_f5_3894_3920 (by decide +kernel)
theorem done_f5_3800_3920 : f5_3800_3920.accept 5 ⟨⟨10240000000,20480000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_3800_3857 done_f5_3863_3920 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
