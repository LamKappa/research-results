import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_15090 : p4_15090.accept 4 ⟨⟨102400000000,107520000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15105 : p4_15105.accept 4 ⟨⟨102400000000,107520000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15090_15116 : f4_15090_15116.accept 4 ⟨⟨102400000000,107520000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15090 done_p4_15105 (by decide +kernel)
theorem done_p4_15121 : p4_15121.accept 4 ⟨⟨107520000000,112640000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15134 : p4_15134.accept 4 ⟨⟨107520000000,112640000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15121_15145 : f4_15121_15145.accept 4 ⟨⟨107520000000,112640000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15121 done_p4_15134 (by decide +kernel)
theorem done_f4_15090_15145 : f4_15090_15145.accept 4 ⟨⟨102400000000,112640000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_15090_15116 done_f4_15121_15145 (by decide +kernel)
theorem done_p4_15151 : p4_15151.accept 4 ⟨⟨102400000000,107520000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15174 : p4_15174.accept 4 ⟨⟨102400000000,104960000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15188 : p4_15188.accept 4 ⟨⟨104960000000,107520000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15174_15197 : f4_15174_15197.accept 4 ⟨⟨102400000000,107520000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15174 done_p4_15188 (by decide +kernel)
theorem done_f4_15151_15197 : f4_15151_15197.accept 4 ⟨⟨102400000000,107520000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15151 done_f4_15174_15197 (by decide +kernel)
theorem done_p4_15201 : p4_15201.accept 4 ⟨⟨107520000000,112640000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15213 : p4_15213.accept 4 ⟨⟨107520000000,112640000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15201_15226 : f4_15201_15226.accept 4 ⟨⟨107520000000,112640000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15201 done_p4_15213 (by decide +kernel)
theorem done_f4_15151_15226 : f4_15151_15226.accept 4 ⟨⟨102400000000,112640000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_15151_15197 done_f4_15201_15226 (by decide +kernel)
theorem done_f4_15090_15226 : f4_15090_15226.accept 4 ⟨⟨102400000000,112640000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_15090_15145 done_f4_15151_15226 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
