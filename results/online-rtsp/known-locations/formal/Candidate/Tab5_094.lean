import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_11821 : p5_11821.accept 5 ⟨⟨40960000000,43520000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11836 : p5_11836.accept 5 ⟨⟨40960000000,43520000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11821_11847 : f5_11821_11847.accept 5 ⟨⟨40960000000,43520000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11821 done_p5_11836 (by decide +kernel)
theorem done_p5_11852 : p5_11852.accept 5 ⟨⟨43520000000,46080000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11867 : p5_11867.accept 5 ⟨⟨43520000000,46080000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11852_11878 : f5_11852_11878.accept 5 ⟨⟨43520000000,46080000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11852 done_p5_11867 (by decide +kernel)
theorem done_f5_11821_11878 : f5_11821_11878.accept 5 ⟨⟨40960000000,46080000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11821_11847 done_f5_11852_11878 (by decide +kernel)
theorem done_p5_11884 : p5_11884.accept 5 ⟨⟨40960000000,43520000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11899 : p5_11899.accept 5 ⟨⟨40960000000,43520000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11884_11910 : f5_11884_11910.accept 5 ⟨⟨40960000000,43520000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11884 done_p5_11899 (by decide +kernel)
theorem done_p5_11915 : p5_11915.accept 5 ⟨⟨43520000000,46080000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11930 : p5_11930.accept 5 ⟨⟨43520000000,46080000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11915_11941 : f5_11915_11941.accept 5 ⟨⟨43520000000,46080000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11915 done_p5_11930 (by decide +kernel)
theorem done_f5_11884_11941 : f5_11884_11941.accept 5 ⟨⟨40960000000,46080000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11884_11910 done_f5_11915_11941 (by decide +kernel)
theorem done_f5_11821_11941 : f5_11821_11941.accept 5 ⟨⟨40960000000,46080000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_11821_11878 done_f5_11884_11941 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
