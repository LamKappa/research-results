import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_20345 : p3_20345.accept 3 ⟨⟨122880000000,128000000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20372 : p3_20372.accept 3 ⟨⟨128000000000,133120000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20392 : p3_20392.accept 3 ⟨⟨128000000000,133120000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_20372_20399 : f3_20372_20399.accept 3 ⟨⟨128000000000,133120000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_20372 done_p3_20392 (by decide +kernel)
theorem done_f3_20345_20399 : f3_20345_20399.accept 3 ⟨⟨122880000000,133120000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_20345 done_f3_20372_20399 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
