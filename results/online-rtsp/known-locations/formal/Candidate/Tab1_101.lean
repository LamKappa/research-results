import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_12205 : p1_12205.accept 1 ⟨⟨81920000000,84480000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12220 : p1_12220.accept 1 ⟨⟨84480000000,87040000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12205_12231 : f1_12205_12231.accept 1 ⟨⟨81920000000,87040000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12205 done_p1_12220 (by decide +kernel)
theorem done_p1_12236 : p1_12236.accept 1 ⟨⟨81920000000,84480000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12251 : p1_12251.accept 1 ⟨⟨84480000000,87040000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12236_12262 : f1_12236_12262.accept 1 ⟨⟨81920000000,87040000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12236 done_p1_12251 (by decide +kernel)
theorem done_f1_12205_12262 : f1_12205_12262.accept 1 ⟨⟨81920000000,87040000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12205_12231 done_f1_12236_12262 (by decide +kernel)
theorem done_p1_12268 : p1_12268.accept 1 ⟨⟨87040000000,92160000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12289 : p1_12289.accept 1 ⟨⟨87040000000,92160000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12268_12307 : f1_12268_12307.accept 1 ⟨⟨87040000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12268 done_p1_12289 (by decide +kernel)
theorem done_f1_12205_12307 : f1_12205_12307.accept 1 ⟨⟨81920000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12205_12262 done_f1_12268_12307 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
