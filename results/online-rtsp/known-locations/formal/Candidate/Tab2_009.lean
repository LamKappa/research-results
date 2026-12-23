import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_1134 : p2_1134.accept 2 ⟨⟨61440000000,66560000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_1146 : p2_1146.accept 2 ⟨⟨61440000000,66560000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1134_1167 : f2_1134_1167.accept 2 ⟨⟨61440000000,66560000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_1134 done_p2_1146 (by decide +kernel)
theorem done_p2_1171 : p2_1171.accept 2 ⟨⟨66560000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_1134_1188 : f2_1134_1188.accept 2 ⟨⟨61440000000,71680000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_1134_1167 done_p2_1171 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
