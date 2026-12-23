import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_13001 : p1_13001.accept 1 ⟨⟨102400000000,107520000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13020 : p1_13020.accept 1 ⟨⟨107520000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13001_13031 : f1_13001_13031.accept 1 ⟨⟨102400000000,112640000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_13001 done_p1_13020 (by decide +kernel)
theorem done_p1_13036 : p1_13036.accept 1 ⟨⟨102400000000,107520000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13063 : p1_13063.accept 1 ⟨⟨107520000000,112640000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13036_13072 : f1_13036_13072.accept 1 ⟨⟨102400000000,112640000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_13036 done_p1_13063 (by decide +kernel)
theorem done_f1_13001_13072 : f1_13001_13072.accept 1 ⟨⟨102400000000,112640000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13001_13031 done_f1_13036_13072 (by decide +kernel)
theorem done_p1_13077 : p1_13077.accept 1 ⟨⟨112640000000,122880000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13096 : p1_13096.accept 1 ⟨⟨112640000000,122880000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13077_13117 : f1_13077_13117.accept 1 ⟨⟨112640000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13077 done_p1_13096 (by decide +kernel)
theorem done_f1_13001_13117 : f1_13001_13117.accept 1 ⟨⟨102400000000,122880000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13001_13072 done_f1_13077_13117 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
