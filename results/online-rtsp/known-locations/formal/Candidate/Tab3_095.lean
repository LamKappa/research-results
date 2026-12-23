import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_12237 : p3_12237.accept 3 ⟨⟨76800000000,79360000000⟩,⟨122880000000,125440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12253 : p3_12253.accept 3 ⟨⟨76800000000,79360000000⟩,⟨125440000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12237_12267 : f3_12237_12267.accept 3 ⟨⟨76800000000,79360000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12237 done_p3_12253 (by decide +kernel)
theorem done_p3_12272 : p3_12272.accept 3 ⟨⟨79360000000,81920000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12237_12294 : f3_12237_12294.accept 3 ⟨⟨76800000000,81920000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12237_12267 done_p3_12272 (by decide +kernel)
theorem done_p3_12300 : p3_12300.accept 3 ⟨⟨76800000000,79360000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12319 : p3_12319.accept 3 ⟨⟨79360000000,81920000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12300_12335 : f3_12300_12335.accept 3 ⟨⟨76800000000,81920000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12300 done_p3_12319 (by decide +kernel)
theorem done_f3_12237_12335 : f3_12237_12335.accept 3 ⟨⟨76800000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12237_12294 done_f3_12300_12335 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
