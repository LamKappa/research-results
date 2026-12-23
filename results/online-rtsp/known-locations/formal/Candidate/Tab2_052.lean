import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_5768 : p2_5768.accept 2 ⟨⟨122880000000,133120000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5787 : p2_5787.accept 2 ⟨⟨122880000000,133120000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5768_5800 : f2_5768_5800.accept 2 ⟨⟨122880000000,133120000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5768 done_p2_5787 (by decide +kernel)
theorem done_p2_5806 : p2_5806.accept 2 ⟨⟨133120000000,143360000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5822 : p2_5822.accept 2 ⟨⟨133120000000,143360000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5806_5829 : f2_5806_5829.accept 2 ⟨⟨133120000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5806 done_p2_5822 (by decide +kernel)
theorem done_f2_5768_5829 : f2_5768_5829.accept 2 ⟨⟨122880000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5768_5800 done_f2_5806_5829 (by decide +kernel)
theorem done_p2_5836 : p2_5836.accept 2 ⟨⟨122880000000,133120000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5858 : p2_5858.accept 2 ⟨⟨122880000000,133120000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5836_5877 : f2_5836_5877.accept 2 ⟨⟨122880000000,133120000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5836 done_p2_5858 (by decide +kernel)
theorem done_p2_5881 : p2_5881.accept 2 ⟨⟨133120000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5836_5898 : f2_5836_5898.accept 2 ⟨⟨122880000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5836_5877 done_p2_5881 (by decide +kernel)
theorem done_f2_5768_5898 : f2_5768_5898.accept 2 ⟨⟨122880000000,143360000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5768_5829 done_f2_5836_5898 (by decide +kernel)
theorem done_p2_5903 : p2_5903.accept 2 ⟨⟨143360000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5768_5917 : f2_5768_5917.accept 2 ⟨⟨122880000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5768_5898 done_p2_5903 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
