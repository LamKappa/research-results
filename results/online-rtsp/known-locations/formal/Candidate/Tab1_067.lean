import Candidate.Sheet1_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_8066 : p1_8066.accept 1 ⟨⟨71680000000,74240000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8083 : p1_8083.accept 1 ⟨⟨74240000000,76800000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8066_8092 : f1_8066_8092.accept 1 ⟨⟨71680000000,76800000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8066 done_p1_8083 (by decide +kernel)
theorem done_p1_8098 : p1_8098.accept 1 ⟨⟨71680000000,74240000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8113 : p1_8113.accept 1 ⟨⟨71680000000,74240000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8098_8136 : f1_8098_8136.accept 1 ⟨⟨71680000000,74240000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8098 done_p1_8113 (by decide +kernel)
theorem done_p1_8140 : p1_8140.accept 1 ⟨⟨74240000000,76800000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8152 : p1_8152.accept 1 ⟨⟨74240000000,76800000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8140_8171 : f1_8140_8171.accept 1 ⟨⟨74240000000,76800000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8140 done_p1_8152 (by decide +kernel)
theorem done_f1_8098_8171 : f1_8098_8171.accept 1 ⟨⟨71680000000,76800000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8098_8136 done_f1_8140_8171 (by decide +kernel)
theorem done_f1_8066_8171 : f1_8066_8171.accept 1 ⟨⟨71680000000,76800000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_8066_8092 done_f1_8098_8171 (by decide +kernel)
theorem done_p1_8177 : p1_8177.accept 1 ⟨⟨76800000000,81920000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8196 : p1_8196.accept 1 ⟨⟨76800000000,79360000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_8223 : p1_8223.accept 1 ⟨⟨79360000000,81920000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_8196_8234 : f1_8196_8234.accept 1 ⟨⟨76800000000,81920000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_8196 done_p1_8223 (by decide +kernel)
theorem done_f1_8177_8234 : f1_8177_8234.accept 1 ⟨⟨76800000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_8177 done_f1_8196_8234 (by decide +kernel)
theorem done_f1_8066_8234 : f1_8066_8234.accept 1 ⟨⟨71680000000,81920000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_8066_8171 done_f1_8177_8234 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
