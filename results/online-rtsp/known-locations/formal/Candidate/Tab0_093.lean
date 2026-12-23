import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9665 : p0_9665.accept 0 ⟨⟨158720000000,160000000000⟩,⟨7680000000,8320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9682 : p0_9682.accept 0 ⟨⟨158720000000,160000000000⟩,⟨8320000000,8960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9665_9701 : f0_9665_9701.accept 0 ⟨⟨158720000000,160000000000⟩,⟨7680000000,8960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_9665 done_p0_9682 (by decide +kernel)
theorem done_p0_9702 : p0_9702.accept 0 ⟨⟨160000000000,161280000000⟩,⟨7680000000,8960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9665_9702 : f0_9665_9702.accept 0 ⟨⟨158720000000,161280000000⟩,⟨7680000000,8960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9665_9701 done_p0_9702 (by decide +kernel)
theorem done_p0_9708 : p0_9708.accept 0 ⟨⟨158720000000,159360000000⟩,⟨8960000000,9600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9721 : p0_9721.accept 0 ⟨⟨159360000000,160000000000⟩,⟨8960000000,9600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9708_9737 : f0_9708_9737.accept 0 ⟨⟨158720000000,160000000000⟩,⟨8960000000,9600000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9708 done_p0_9721 (by decide +kernel)
theorem done_p0_9741 : p0_9741.accept 0 ⟨⟨158720000000,160000000000⟩,⟨9600000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9708_9752 : f0_9708_9752.accept 0 ⟨⟨158720000000,160000000000⟩,⟨8960000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9708_9737 done_p0_9741 (by decide +kernel)
theorem done_p0_9753 : p0_9753.accept 0 ⟨⟨160000000000,161280000000⟩,⟨8960000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9708_9753 : f0_9708_9753.accept 0 ⟨⟨158720000000,161280000000⟩,⟨8960000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9708_9752 done_p0_9753 (by decide +kernel)
theorem done_f0_9665_9753 : f0_9665_9753.accept 0 ⟨⟨158720000000,161280000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9665_9702 done_f0_9708_9753 (by decide +kernel)
theorem done_p0_9754 : p0_9754.accept 0 ⟨⟨161280000000,163840000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9665_9754 : f0_9665_9754.accept 0 ⟨⟨158720000000,163840000000⟩,⟨7680000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_9665_9753 done_p0_9754 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
