import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_1195 : p2_1195.accept 2 ⟨⟨61440000000,64000000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1218 : p2_1218.accept 2 ⟨⟨64000000000,66560000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1195_1235 : f2_1195_1235.accept 2 ⟨⟨61440000000,66560000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1195 done_p2_1218 (by decide +kernel)
theorem done_p2_1241 : p2_1241.accept 2 ⟨⟨61440000000,64000000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1262 : p2_1262.accept 2 ⟨⟨61440000000,64000000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1241_1283 : f2_1241_1283.accept 2 ⟨⟨61440000000,64000000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1241 done_p2_1262 (by decide +kernel)
theorem done_p2_1288 : p2_1288.accept 2 ⟨⟨64000000000,66560000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1311 : p2_1311.accept 2 ⟨⟨64000000000,65280000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1330 : p2_1330.accept 2 ⟨⟨65280000000,66560000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1311_1342 : f2_1311_1342.accept 2 ⟨⟨64000000000,66560000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_1311 done_p2_1330 (by decide +kernel)
theorem done_f2_1288_1342 : f2_1288_1342.accept 2 ⟨⟨64000000000,66560000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1288 done_f2_1311_1342 (by decide +kernel)
theorem done_f2_1241_1342 : f2_1241_1342.accept 2 ⟨⟨61440000000,66560000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1241_1283 done_f2_1288_1342 (by decide +kernel)
theorem done_f2_1195_1342 : f2_1195_1342.accept 2 ⟨⟨61440000000,66560000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_1195_1235 done_f2_1241_1342 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
