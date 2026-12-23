import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_17098 : p4_17098.accept 4 ⟨⟨92160000000,94720000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17114 : p4_17114.accept 4 ⟨⟨94720000000,97280000000⟩,⟨184320000000,186880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17129 : p4_17129.accept 4 ⟨⟨94720000000,97280000000⟩,⟨186880000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17114_17140 : f4_17114_17140.accept 4 ⟨⟨94720000000,97280000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17114 done_p4_17129 (by decide +kernel)
theorem done_f4_17098_17140 : f4_17098_17140.accept 4 ⟨⟨92160000000,97280000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17098 done_f4_17114_17140 (by decide +kernel)
theorem done_p4_17145 : p4_17145.accept 4 ⟨⟨92160000000,94720000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17158 : p4_17158.accept 4 ⟨⟨94720000000,97280000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17145_17171 : f4_17145_17171.accept 4 ⟨⟨92160000000,97280000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17145 done_p4_17158 (by decide +kernel)
theorem done_f4_17098_17171 : f4_17098_17171.accept 4 ⟨⟨92160000000,97280000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_17098_17140 done_f4_17145_17171 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
