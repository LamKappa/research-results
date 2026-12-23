import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_9923 : p1_9923.accept 1 ⟨⟨71680000000,76800000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9947 : p1_9947.accept 1 ⟨⟨76800000000,81920000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9964 : p1_9964.accept 1 ⟨⟨76800000000,81920000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9947_9975 : f1_9947_9975.accept 1 ⟨⟨76800000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9947 done_p1_9964 (by decide +kernel)
theorem done_f1_9923_9975 : f1_9923_9975.accept 1 ⟨⟨71680000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9923 done_f1_9947_9975 (by decide +kernel)
theorem done_p1_9980 : p1_9980.accept 1 ⟨⟨71680000000,76800000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10003 : p1_10003.accept 1 ⟨⟨76800000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9980_10014 : f1_9980_10014.accept 1 ⟨⟨71680000000,81920000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9980 done_p1_10003 (by decide +kernel)
theorem done_f1_9923_10014 : f1_9923_10014.accept 1 ⟨⟨71680000000,81920000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9923_9975 done_f1_9980_10014 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
