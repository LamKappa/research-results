import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_7003 : p2_7003.accept 2 ⟨⟨81920000000,84480000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7021 : p2_7021.accept 2 ⟨⟨84480000000,87040000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7003_7035 : f2_7003_7035.accept 2 ⟨⟨81920000000,87040000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_7003 done_p2_7021 (by decide +kernel)
theorem done_p2_7040 : p2_7040.accept 2 ⟨⟨81920000000,87040000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7003_7056 : f2_7003_7056.accept 2 ⟨⟨81920000000,87040000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_7003_7035 done_p2_7040 (by decide +kernel)
theorem done_p2_7062 : p2_7062.accept 2 ⟨⟨87040000000,92160000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7087 : p2_7087.accept 2 ⟨⟨87040000000,92160000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7062_7107 : f2_7062_7107.accept 2 ⟨⟨87040000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7062 done_p2_7087 (by decide +kernel)
theorem done_f2_7003_7107 : f2_7003_7107.accept 2 ⟨⟨81920000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7003_7056 done_f2_7062_7107 (by decide +kernel)
theorem done_p2_7113 : p2_7113.accept 2 ⟨⟨81920000000,87040000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7133 : p2_7133.accept 2 ⟨⟨81920000000,87040000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7113_7149 : f2_7113_7149.accept 2 ⟨⟨81920000000,87040000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7113 done_p2_7133 (by decide +kernel)
theorem done_p2_7155 : p2_7155.accept 2 ⟨⟨87040000000,92160000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7173 : p2_7173.accept 2 ⟨⟨87040000000,92160000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7155_7184 : f2_7155_7184.accept 2 ⟨⟨87040000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7155 done_p2_7173 (by decide +kernel)
theorem done_f2_7113_7184 : f2_7113_7184.accept 2 ⟨⟨81920000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7113_7149 done_f2_7155_7184 (by decide +kernel)
theorem done_f2_7003_7184 : f2_7003_7184.accept 2 ⟨⟨81920000000,92160000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_7003_7107 done_f2_7113_7184 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
