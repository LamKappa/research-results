import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_12799 : p1_12799.accept 1 ⟨⟨97280000000,99840000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12807 : p1_12807.accept 1 ⟨⟨97280000000,99840000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12799_12824 : f1_12799_12824.accept 1 ⟨⟨97280000000,99840000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12799 done_p1_12807 (by decide +kernel)
theorem done_p1_12829 : p1_12829.accept 1 ⟨⟨99840000000,102400000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12799_12841 : f1_12799_12841.accept 1 ⟨⟨97280000000,102400000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12799_12824 done_p1_12829 (by decide +kernel)
theorem done_p1_12848 : p1_12848.accept 1 ⟨⟨97280000000,99840000000⟩,⟨107520000000,110080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12870 : p1_12870.accept 1 ⟨⟨97280000000,99840000000⟩,⟨110080000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12848_12875 : f1_12848_12875.accept 1 ⟨⟨97280000000,99840000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12848 done_p1_12870 (by decide +kernel)
theorem done_p1_12879 : p1_12879.accept 1 ⟨⟨99840000000,102400000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12848_12884 : f1_12848_12884.accept 1 ⟨⟨97280000000,102400000000⟩,⟨107520000000,112640000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12848_12875 done_p1_12879 (by decide +kernel)
theorem done_f1_12799_12884 : f1_12799_12884.accept 1 ⟨⟨97280000000,102400000000⟩,⟨102400000000,112640000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12799_12841 done_f1_12848_12884 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
