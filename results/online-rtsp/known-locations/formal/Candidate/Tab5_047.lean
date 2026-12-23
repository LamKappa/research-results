import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_5788 : p5_5788.accept 5 ⟨⟨25600000000,28160000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5803 : p5_5803.accept 5 ⟨⟨25600000000,28160000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5788_5814 : f5_5788_5814.accept 5 ⟨⟨25600000000,28160000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5788 done_p5_5803 (by decide +kernel)
theorem done_p5_5819 : p5_5819.accept 5 ⟨⟨28160000000,30720000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5834 : p5_5834.accept 5 ⟨⟨28160000000,30720000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5819_5845 : f5_5819_5845.accept 5 ⟨⟨28160000000,30720000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5819 done_p5_5834 (by decide +kernel)
theorem done_f5_5788_5845 : f5_5788_5845.accept 5 ⟨⟨25600000000,30720000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5788_5814 done_f5_5819_5845 (by decide +kernel)
theorem done_p5_5851 : p5_5851.accept 5 ⟨⟨25600000000,28160000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5866 : p5_5866.accept 5 ⟨⟨25600000000,28160000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5851_5877 : f5_5851_5877.accept 5 ⟨⟨25600000000,28160000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5851 done_p5_5866 (by decide +kernel)
theorem done_p5_5882 : p5_5882.accept 5 ⟨⟨28160000000,30720000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_5897 : p5_5897.accept 5 ⟨⟨28160000000,30720000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_5882_5908 : f5_5882_5908.accept 5 ⟨⟨28160000000,30720000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_5882 done_p5_5897 (by decide +kernel)
theorem done_f5_5851_5908 : f5_5851_5908.accept 5 ⟨⟨25600000000,30720000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_5851_5877 done_f5_5882_5908 (by decide +kernel)
theorem done_f5_5788_5908 : f5_5788_5908.accept 5 ⟨⟨25600000000,30720000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_5788_5845 done_f5_5851_5908 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
