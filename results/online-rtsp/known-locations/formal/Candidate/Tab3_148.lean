import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_18788 : p3_18788.accept 3 ⟨⟨143360000000,153600000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18802 : p3_18802.accept 3 ⟨⟨143360000000,148480000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18827 : p3_18827.accept 3 ⟨⟨148480000000,153600000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18802_18830 : f3_18802_18830.accept 3 ⟨⟨143360000000,153600000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18802 done_p3_18827 (by decide +kernel)
theorem done_f3_18788_18830 : f3_18788_18830.accept 3 ⟨⟨143360000000,153600000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18788 done_f3_18802_18830 (by decide +kernel)
theorem done_p3_18834 : p3_18834.accept 3 ⟨⟨153600000000,163840000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18788_18843 : f3_18788_18843.accept 3 ⟨⟨143360000000,163840000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18788_18830 done_p3_18834 (by decide +kernel)
theorem done_p3_18851 : p3_18851.accept 3 ⟨⟨143360000000,148480000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18874 : p3_18874.accept 3 ⟨⟨148480000000,153600000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18851_18878 : f3_18851_18878.accept 3 ⟨⟨143360000000,153600000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18851 done_p3_18874 (by decide +kernel)
theorem done_p3_18883 : p3_18883.accept 3 ⟨⟨143360000000,153600000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18851_18893 : f3_18851_18893.accept 3 ⟨⟨143360000000,153600000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18851_18878 done_p3_18883 (by decide +kernel)
theorem done_p3_18896 : p3_18896.accept 3 ⟨⟨153600000000,163840000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18851_18900 : f3_18851_18900.accept 3 ⟨⟨143360000000,163840000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18851_18893 done_p3_18896 (by decide +kernel)
theorem done_f3_18788_18900 : f3_18788_18900.accept 3 ⟨⟨143360000000,163840000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18788_18843 done_f3_18851_18900 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
