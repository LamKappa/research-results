import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_7192 : p3_7192.accept 3 ⟨⟨43520000000,44800000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7213 : p3_7213.accept 3 ⟨⟨44800000000,46080000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7192_7216 : f3_7192_7216.accept 3 ⟨⟨43520000000,46080000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7192 done_p3_7213 (by decide +kernel)
theorem done_p3_7222 : p3_7222.accept 3 ⟨⟨43520000000,44800000000⟩,⟨64000000000,65280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7245 : p3_7245.accept 3 ⟨⟨43520000000,44160000000⟩,⟨65280000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7265 : p3_7265.accept 3 ⟨⟨44160000000,44800000000⟩,⟨65280000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7245_7284 : f3_7245_7284.accept 3 ⟨⟨43520000000,44800000000⟩,⟨65280000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7245 done_p3_7265 (by decide +kernel)
theorem done_f3_7222_7284 : f3_7222_7284.accept 3 ⟨⟨43520000000,44800000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7222 done_f3_7245_7284 (by decide +kernel)
theorem done_p3_7288 : p3_7288.accept 3 ⟨⟨44800000000,46080000000⟩,⟨64000000000,65280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7299 : p3_7299.accept 3 ⟨⟨44800000000,45440000000⟩,⟨65280000000,65920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7310 : p3_7310.accept 3 ⟨⟨44800000000,45120000000⟩,⟨65920000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7324 : p3_7324.accept 3 ⟨⟨45120000000,45440000000⟩,⟨65920000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7310_7334 : f3_7310_7334.accept 3 ⟨⟨44800000000,45440000000⟩,⟨65920000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7310 done_p3_7324 (by decide +kernel)
theorem done_f3_7299_7334 : f3_7299_7334.accept 3 ⟨⟨44800000000,45440000000⟩,⟨65280000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7299 done_f3_7310_7334 (by decide +kernel)
theorem done_p3_7336 : p3_7336.accept 3 ⟨⟨45440000000,46080000000⟩,⟨65280000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7299_7343 : f3_7299_7343.accept 3 ⟨⟨44800000000,46080000000⟩,⟨65280000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7299_7334 done_p3_7336 (by decide +kernel)
theorem done_f3_7288_7343 : f3_7288_7343.accept 3 ⟨⟨44800000000,46080000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7288 done_f3_7299_7343 (by decide +kernel)
theorem done_f3_7222_7343 : f3_7222_7343.accept 3 ⟨⟨43520000000,46080000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_7222_7284 done_f3_7288_7343 (by decide +kernel)
theorem done_f3_7192_7343 : f3_7192_7343.accept 3 ⟨⟨43520000000,46080000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7192_7216 done_f3_7222_7343 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
