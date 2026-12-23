import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_19094 : p3_19094.accept 3 ⟨⟨81920000000,92160000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19111 : p3_19111.accept 3 ⟨⟨81920000000,87040000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19134 : p3_19134.accept 3 ⟨⟨87040000000,92160000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19111_19138 : f3_19111_19138.accept 3 ⟨⟨81920000000,92160000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19111 done_p3_19134 (by decide +kernel)
theorem done_f3_19094_19138 : f3_19094_19138.accept 3 ⟨⟨81920000000,92160000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19094 done_f3_19111_19138 (by decide +kernel)
theorem done_p3_19145 : p3_19145.accept 3 ⟨⟨92160000000,97280000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19170 : p3_19170.accept 3 ⟨⟨97280000000,102400000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19184 : p3_19184.accept 3 ⟨⟨97280000000,102400000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19170_19196 : f3_19170_19196.accept 3 ⟨⟨97280000000,102400000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19170 done_p3_19184 (by decide +kernel)
theorem done_f3_19145_19196 : f3_19145_19196.accept 3 ⟨⟨92160000000,102400000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19145 done_f3_19170_19196 (by decide +kernel)
theorem done_p3_19200 : p3_19200.accept 3 ⟨⟨92160000000,97280000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19209 : p3_19209.accept 3 ⟨⟨97280000000,102400000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19200_19229 : f3_19200_19229.accept 3 ⟨⟨92160000000,102400000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19200 done_p3_19209 (by decide +kernel)
theorem done_f3_19145_19229 : f3_19145_19229.accept 3 ⟨⟨92160000000,102400000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19145_19196 done_f3_19200_19229 (by decide +kernel)
theorem done_f3_19094_19229 : f3_19094_19229.accept 3 ⟨⟨81920000000,102400000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_19094_19138 done_f3_19145_19229 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
