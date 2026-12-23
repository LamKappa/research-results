import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_18022 : p3_18022.accept 3 ⟨⟨143360000000,144640000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18043 : p3_18043.accept 3 ⟨⟨144640000000,145920000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18022_18056 : f3_18022_18056.accept 3 ⟨⟨143360000000,145920000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18022 done_p3_18043 (by decide +kernel)
theorem done_p3_18058 : p3_18058.accept 3 ⟨⟨143360000000,144640000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18063 : p3_18063.accept 3 ⟨⟨144640000000,145920000000⟩,⟨84480000000,85760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18091 : p3_18091.accept 3 ⟨⟨144640000000,145280000000⟩,⟨85760000000,86400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18119 : p3_18119.accept 3 ⟨⟨144640000000,145280000000⟩,⟨86400000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18091_18132 : f3_18091_18132.accept 3 ⟨⟨144640000000,145280000000⟩,⟨85760000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18091 done_p3_18119 (by decide +kernel)
theorem done_p3_18136 : p3_18136.accept 3 ⟨⟨145280000000,145920000000⟩,⟨85760000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18091_18145 : f3_18091_18145.accept 3 ⟨⟨144640000000,145920000000⟩,⟨85760000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18091_18132 done_p3_18136 (by decide +kernel)
theorem done_f3_18063_18145 : f3_18063_18145.accept 3 ⟨⟨144640000000,145920000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18063 done_f3_18091_18145 (by decide +kernel)
theorem done_f3_18058_18145 : f3_18058_18145.accept 3 ⟨⟨143360000000,145920000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_18058 done_f3_18063_18145 (by decide +kernel)
theorem done_f3_18022_18145 : f3_18022_18145.accept 3 ⟨⟨143360000000,145920000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18022_18056 done_f3_18058_18145 (by decide +kernel)
theorem done_p3_18150 : p3_18150.accept 3 ⟨⟨145920000000,148480000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18164 : p3_18164.accept 3 ⟨⟨145920000000,148480000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18150_18182 : f3_18150_18182.accept 3 ⟨⟨145920000000,148480000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18150 done_p3_18164 (by decide +kernel)
theorem done_f3_18022_18182 : f3_18022_18182.accept 3 ⟨⟨143360000000,148480000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18022_18145 done_f3_18150_18182 (by decide +kernel)
theorem done_p3_18184 : p3_18184.accept 3 ⟨⟨143360000000,148480000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18022_18185 : f3_18022_18185.accept 3 ⟨⟨143360000000,148480000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18022_18182 done_p3_18184 (by decide +kernel)
theorem done_p3_18188 : p3_18188.accept 3 ⟨⟨148480000000,153600000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18022_18192 : f3_18022_18192.accept 3 ⟨⟨143360000000,153600000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18022_18185 done_p3_18188 (by decide +kernel)
theorem done_p3_18194 : p3_18194.accept 3 ⟨⟨143360000000,153600000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18022_18199 : f3_18022_18199.accept 3 ⟨⟨143360000000,153600000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18022_18192 done_p3_18194 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
