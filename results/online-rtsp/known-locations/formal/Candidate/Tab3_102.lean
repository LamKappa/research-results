import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_13184 : p3_13184.accept 3 ⟨⟨40960000000,46080000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13211 : p3_13211.accept 3 ⟨⟨46080000000,51200000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13227 : p3_13227.accept 3 ⟨⟨46080000000,51200000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13211_13239 : f3_13211_13239.accept 3 ⟨⟨46080000000,51200000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13211 done_p3_13227 (by decide +kernel)
theorem done_f3_13184_13239 : f3_13184_13239.accept 3 ⟨⟨40960000000,51200000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_13184 done_f3_13211_13239 (by decide +kernel)
theorem done_p3_13245 : p3_13245.accept 3 ⟨⟨40960000000,46080000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13260 : p3_13260.accept 3 ⟨⟨40960000000,46080000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13245_13271 : f3_13245_13271.accept 3 ⟨⟨40960000000,46080000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13245 done_p3_13260 (by decide +kernel)
theorem done_p3_13276 : p3_13276.accept 3 ⟨⟨46080000000,51200000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13245_13298 : f3_13245_13298.accept 3 ⟨⟨40960000000,51200000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13245_13271 done_p3_13276 (by decide +kernel)
theorem done_f3_13184_13298 : f3_13184_13298.accept 3 ⟨⟨40960000000,51200000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13184_13239 done_f3_13245_13298 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
