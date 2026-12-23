import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_10020 : p1_10020.accept 1 ⟨⟨61440000000,66560000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10029 : p1_10029.accept 1 ⟨⟨66560000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10020_10047 : f1_10020_10047.accept 1 ⟨⟨61440000000,71680000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_10020 done_p1_10029 (by decide +kernel)
theorem done_p1_10051 : p1_10051.accept 1 ⟨⟨61440000000,71680000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10020_10062 : f1_10020_10062.accept 1 ⟨⟨61440000000,71680000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10020_10047 done_p1_10051 (by decide +kernel)
theorem done_p1_10069 : p1_10069.accept 1 ⟨⟨71680000000,76800000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10084 : p1_10084.accept 1 ⟨⟨71680000000,76800000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10069_10095 : f1_10069_10095.accept 1 ⟨⟨71680000000,76800000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10069 done_p1_10084 (by decide +kernel)
theorem done_p1_10099 : p1_10099.accept 1 ⟨⟨76800000000,81920000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10069_10116 : f1_10069_10116.accept 1 ⟨⟨71680000000,81920000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10069_10095 done_p1_10099 (by decide +kernel)
theorem done_p1_10121 : p1_10121.accept 1 ⟨⟨71680000000,76800000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10139 : p1_10139.accept 1 ⟨⟨76800000000,81920000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10121_10155 : f1_10121_10155.accept 1 ⟨⟨71680000000,81920000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_10121 done_p1_10139 (by decide +kernel)
theorem done_f1_10069_10155 : f1_10069_10155.accept 1 ⟨⟨71680000000,81920000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10069_10116 done_f1_10121_10155 (by decide +kernel)
theorem done_f1_10020_10155 : f1_10020_10155.accept 1 ⟨⟨61440000000,81920000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10020_10062 done_f1_10069_10155 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
