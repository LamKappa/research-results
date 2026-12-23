import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_2115 : p2_2115.accept 2 ⟨⟨61440000000,66560000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2130 : p2_2130.accept 2 ⟨⟨61440000000,66560000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2115_2141 : f2_2115_2141.accept 2 ⟨⟨61440000000,66560000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2115 done_p2_2130 (by decide +kernel)
theorem done_p2_2146 : p2_2146.accept 2 ⟨⟨66560000000,71680000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2161 : p2_2161.accept 2 ⟨⟨66560000000,71680000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2146_2172 : f2_2146_2172.accept 2 ⟨⟨66560000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2146 done_p2_2161 (by decide +kernel)
theorem done_f2_2115_2172 : f2_2115_2172.accept 2 ⟨⟨61440000000,71680000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2115_2141 done_f2_2146_2172 (by decide +kernel)
theorem done_p2_2178 : p2_2178.accept 2 ⟨⟨61440000000,66560000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2193 : p2_2193.accept 2 ⟨⟨61440000000,66560000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2178_2204 : f2_2178_2204.accept 2 ⟨⟨61440000000,66560000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2178 done_p2_2193 (by decide +kernel)
theorem done_p2_2209 : p2_2209.accept 2 ⟨⟨66560000000,71680000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2224 : p2_2224.accept 2 ⟨⟨66560000000,71680000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2209_2235 : f2_2209_2235.accept 2 ⟨⟨66560000000,71680000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2209 done_p2_2224 (by decide +kernel)
theorem done_f2_2178_2235 : f2_2178_2235.accept 2 ⟨⟨61440000000,71680000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2178_2204 done_f2_2209_2235 (by decide +kernel)
theorem done_f2_2115_2235 : f2_2115_2235.accept 2 ⟨⟨61440000000,71680000000⟩,⟨102400000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2115_2172 done_f2_2178_2235 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
