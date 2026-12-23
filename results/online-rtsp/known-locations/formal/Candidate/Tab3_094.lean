import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_12148 : p3_12148.accept 3 ⟨⟨71680000000,74240000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12166 : p3_12166.accept 3 ⟨⟨74240000000,76800000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12148_12181 : f3_12148_12181.accept 3 ⟨⟨71680000000,76800000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12148 done_p3_12166 (by decide +kernel)
theorem done_p3_12187 : p3_12187.accept 3 ⟨⟨71680000000,74240000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12213 : p3_12213.accept 3 ⟨⟨74240000000,76800000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12187_12230 : f3_12187_12230.accept 3 ⟨⟨71680000000,76800000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12187 done_p3_12213 (by decide +kernel)
theorem done_f3_12148_12230 : f3_12148_12230.accept 3 ⟨⟨71680000000,76800000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12148_12181 done_f3_12187_12230 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
