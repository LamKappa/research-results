import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_7091 : p3_7091.accept 3 ⟨⟨40960000000,42240000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7116 : p3_7116.accept 3 ⟨⟨42240000000,43520000000⟩,⟨61440000000,62720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7130 : p3_7130.accept 3 ⟨⟨42240000000,43520000000⟩,⟨62720000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7116_7141 : f3_7116_7141.accept 3 ⟨⟨42240000000,43520000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7116 done_p3_7130 (by decide +kernel)
theorem done_f3_7091_7141 : f3_7091_7141.accept 3 ⟨⟨40960000000,43520000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7091 done_f3_7116_7141 (by decide +kernel)
theorem done_p3_7145 : p3_7145.accept 3 ⟨⟨40960000000,42240000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7155 : p3_7155.accept 3 ⟨⟨42240000000,42880000000⟩,⟨64000000000,65280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7167 : p3_7167.accept 3 ⟨⟨42880000000,43520000000⟩,⟨64000000000,65280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7155_7183 : f3_7155_7183.accept 3 ⟨⟨42240000000,43520000000⟩,⟨64000000000,65280000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7155 done_p3_7167 (by decide +kernel)
theorem done_p3_7185 : p3_7185.accept 3 ⟨⟨42240000000,43520000000⟩,⟨65280000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7155_7186 : f3_7155_7186.accept 3 ⟨⟨42240000000,43520000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7155_7183 done_p3_7185 (by decide +kernel)
theorem done_f3_7145_7186 : f3_7145_7186.accept 3 ⟨⟨40960000000,43520000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7145 done_f3_7155_7186 (by decide +kernel)
theorem done_f3_7091_7186 : f3_7091_7186.accept 3 ⟨⟨40960000000,43520000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_7091_7141 done_f3_7145_7186 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
