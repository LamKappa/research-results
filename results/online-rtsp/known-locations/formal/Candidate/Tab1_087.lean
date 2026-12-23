import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_10621 : p1_10621.accept 1 ⟨⟨40960000000,61440000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10645 : p1_10645.accept 1 ⟨⟨40960000000,61440000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10621_10660 : f1_10621_10660.accept 1 ⟨⟨40960000000,61440000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10621 done_p1_10645 (by decide +kernel)
theorem done_p1_10665 : p1_10665.accept 1 ⟨⟨61440000000,81920000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10680 : p1_10680.accept 1 ⟨⟨61440000000,81920000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10665_10701 : f1_10665_10701.accept 1 ⟨⟨61440000000,81920000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10665 done_p1_10680 (by decide +kernel)
theorem done_f1_10621_10701 : f1_10621_10701.accept 1 ⟨⟨40960000000,81920000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10621_10660 done_f1_10665_10701 (by decide +kernel)
theorem done_p1_10707 : p1_10707.accept 1 ⟨⟨40960000000,61440000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10722 : p1_10722.accept 1 ⟨⟨40960000000,61440000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10707_10735 : f1_10707_10735.accept 1 ⟨⟨40960000000,61440000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10707 done_p1_10722 (by decide +kernel)
theorem done_p1_10740 : p1_10740.accept 1 ⟨⟨61440000000,81920000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10755 : p1_10755.accept 1 ⟨⟨61440000000,81920000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10740_10766 : f1_10740_10766.accept 1 ⟨⟨61440000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10740 done_p1_10755 (by decide +kernel)
theorem done_f1_10707_10766 : f1_10707_10766.accept 1 ⟨⟨40960000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10707_10735 done_f1_10740_10766 (by decide +kernel)
theorem done_f1_10621_10766 : f1_10621_10766.accept 1 ⟨⟨40960000000,81920000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10621_10701 done_f1_10707_10766 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
