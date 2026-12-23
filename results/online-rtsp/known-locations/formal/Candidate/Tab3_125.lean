import Candidate.Sheet3_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_16160 : p3_16160.accept 3 ⟨⟨143360000000,163840000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16179 : p3_16179.accept 3 ⟨⟨143360000000,153600000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16195 : p3_16195.accept 3 ⟨⟨143360000000,148480000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16209 : p3_16209.accept 3 ⟨⟨143360000000,145920000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16231 : p3_16231.accept 3 ⟨⟨145920000000,148480000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16209_16239 : f3_16209_16239.accept 3 ⟨⟨143360000000,148480000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16209 done_p3_16231 (by decide +kernel)
theorem done_f3_16195_16239 : f3_16195_16239.accept 3 ⟨⟨143360000000,148480000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16195 done_f3_16209_16239 (by decide +kernel)
theorem done_p3_16242 : p3_16242.accept 3 ⟨⟨148480000000,153600000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16195_16246 : f3_16195_16246.accept 3 ⟨⟨143360000000,153600000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16195_16239 done_p3_16242 (by decide +kernel)
theorem done_f3_16179_16246 : f3_16179_16246.accept 3 ⟨⟨143360000000,153600000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16179 done_f3_16195_16246 (by decide +kernel)
theorem done_p3_16250 : p3_16250.accept 3 ⟨⟨153600000000,163840000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16179_16257 : f3_16179_16257.accept 3 ⟨⟨143360000000,163840000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16179_16246 done_p3_16250 (by decide +kernel)
theorem done_f3_16160_16257 : f3_16160_16257.accept 3 ⟨⟨143360000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16160 done_f3_16179_16257 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
