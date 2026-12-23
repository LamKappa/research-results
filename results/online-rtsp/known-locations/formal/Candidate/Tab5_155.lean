import Candidate.Sheet5_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_19799 : p5_19799.accept 5 ⟨⟨81920000000,102400000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19814 : p5_19814.accept 5 ⟨⟨81920000000,102400000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19799_19831 : f5_19799_19831.accept 5 ⟨⟨81920000000,102400000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19799 done_p5_19814 (by decide +kernel)
theorem done_p5_19834 : p5_19834.accept 5 ⟨⟨102400000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19799_19840 : f5_19799_19840.accept 5 ⟨⟨81920000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19799_19831 done_p5_19834 (by decide +kernel)
theorem done_p5_19847 : p5_19847.accept 5 ⟨⟨81920000000,92160000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_19860 : p5_19860.accept 5 ⟨⟨81920000000,92160000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19847_19871 : f5_19847_19871.accept 5 ⟨⟨81920000000,92160000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_19847 done_p5_19860 (by decide +kernel)
theorem done_p5_19875 : p5_19875.accept 5 ⟨⟨92160000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19847_19898 : f5_19847_19898.accept 5 ⟨⟨81920000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19847_19871 done_p5_19875 (by decide +kernel)
theorem done_p5_19903 : p5_19903.accept 5 ⟨⟨102400000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19847_19917 : f5_19847_19917.accept 5 ⟨⟨81920000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19847_19898 done_p5_19903 (by decide +kernel)
theorem done_f5_19799_19917 : f5_19799_19917.accept 5 ⟨⟨81920000000,122880000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_19799_19840 done_f5_19847_19917 (by decide +kernel)
theorem done_p5_19922 : p5_19922.accept 5 ⟨⟨122880000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_19799_19932 : f5_19799_19932.accept 5 ⟨⟨81920000000,163840000000⟩,⟨0,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_19799_19917 done_p5_19922 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
