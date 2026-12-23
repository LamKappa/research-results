import Candidate.Sheet4_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_18088 : p4_18088.accept 4 ⟨⟨102400000000,104960000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18105 : p4_18105.accept 4 ⟨⟨104960000000,107520000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18088_18122 : f4_18088_18122.accept 4 ⟨⟨102400000000,107520000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18088 done_p4_18105 (by decide +kernel)
theorem done_p4_18128 : p4_18128.accept 4 ⟨⟨102400000000,104960000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18151 : p4_18151.accept 4 ⟨⟨104960000000,107520000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18128_18167 : f4_18128_18167.accept 4 ⟨⟨102400000000,107520000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18128 done_p4_18151 (by decide +kernel)
theorem done_f4_18088_18167 : f4_18088_18167.accept 4 ⟨⟨102400000000,107520000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18088_18122 done_f4_18128_18167 (by decide +kernel)
theorem done_p4_18174 : p4_18174.accept 4 ⟨⟨107520000000,110080000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18193 : p4_18193.accept 4 ⟨⟨110080000000,112640000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18174_18205 : f4_18174_18205.accept 4 ⟨⟨107520000000,112640000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18174 done_p4_18193 (by decide +kernel)
theorem done_p4_18210 : p4_18210.accept 4 ⟨⟨107520000000,110080000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_18229 : p4_18229.accept 4 ⟨⟨110080000000,112640000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_18210_18242 : f4_18210_18242.accept 4 ⟨⟨107520000000,112640000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_18210 done_p4_18229 (by decide +kernel)
theorem done_f4_18174_18242 : f4_18174_18242.accept 4 ⟨⟨107520000000,112640000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_18174_18205 done_f4_18210_18242 (by decide +kernel)
theorem done_f4_18088_18242 : f4_18088_18242.accept 4 ⟨⟨102400000000,112640000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_18088_18167 done_f4_18174_18242 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
