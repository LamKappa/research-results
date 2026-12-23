import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_12094 : p1_12094.accept 1 ⟨⟨81920000000,84480000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12117 : p1_12117.accept 1 ⟨⟨84480000000,87040000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12094_12128 : f1_12094_12128.accept 1 ⟨⟨81920000000,87040000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12094 done_p1_12117 (by decide +kernel)
theorem done_p1_12134 : p1_12134.accept 1 ⟨⟨81920000000,84480000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12152 : p1_12152.accept 1 ⟨⟨84480000000,87040000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12134_12163 : f1_12134_12163.accept 1 ⟨⟨81920000000,87040000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12134 done_p1_12152 (by decide +kernel)
theorem done_f1_12094_12163 : f1_12094_12163.accept 1 ⟨⟨81920000000,87040000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12094_12128 done_f1_12134_12163 (by decide +kernel)
theorem done_p1_12168 : p1_12168.accept 1 ⟨⟨87040000000,92160000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12184 : p1_12184.accept 1 ⟨⟨87040000000,92160000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12168_12198 : f1_12168_12198.accept 1 ⟨⟨87040000000,92160000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12168 done_p1_12184 (by decide +kernel)
theorem done_f1_12094_12198 : f1_12094_12198.accept 1 ⟨⟨81920000000,92160000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12094_12163 done_f1_12168_12198 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
