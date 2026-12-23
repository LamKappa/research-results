import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_3755 : p2_3755.accept 2 ⟨⟨40960000000,61440000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3773 : p2_3773.accept 2 ⟨⟨40960000000,61440000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3755_3786 : f2_3755_3786.accept 2 ⟨⟨40960000000,61440000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_3755 done_p2_3773 (by decide +kernel)
theorem done_p2_3793 : p2_3793.accept 2 ⟨⟨61440000000,71680000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3813 : p2_3813.accept 2 ⟨⟨71680000000,81920000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3793_3836 : f2_3793_3836.accept 2 ⟨⟨61440000000,81920000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3793 done_p2_3813 (by decide +kernel)
theorem done_p2_3841 : p2_3841.accept 2 ⟨⟨61440000000,71680000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_3854 : p2_3854.accept 2 ⟨⟨71680000000,81920000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_3841_3867 : f2_3841_3867.accept 2 ⟨⟨61440000000,81920000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_3841 done_p2_3854 (by decide +kernel)
theorem done_f2_3793_3867 : f2_3793_3867.accept 2 ⟨⟨61440000000,81920000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_3793_3836 done_f2_3841_3867 (by decide +kernel)
theorem done_f2_3755_3867 : f2_3755_3867.accept 2 ⟨⟨40960000000,81920000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_3755_3786 done_f2_3793_3867 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
