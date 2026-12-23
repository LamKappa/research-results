import Candidate.Sheet5_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_14498 : p5_14498.accept 5 ⟨⟨61440000000,64000000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14513 : p5_14513.accept 5 ⟨⟨61440000000,64000000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14498_14524 : f5_14498_14524.accept 5 ⟨⟨61440000000,64000000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14498 done_p5_14513 (by decide +kernel)
theorem done_p5_14529 : p5_14529.accept 5 ⟨⟨64000000000,66560000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14544 : p5_14544.accept 5 ⟨⟨64000000000,66560000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14529_14555 : f5_14529_14555.accept 5 ⟨⟨64000000000,66560000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14529 done_p5_14544 (by decide +kernel)
theorem done_f5_14498_14555 : f5_14498_14555.accept 5 ⟨⟨61440000000,66560000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14498_14524 done_f5_14529_14555 (by decide +kernel)
theorem done_p5_14561 : p5_14561.accept 5 ⟨⟨61440000000,64000000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14576 : p5_14576.accept 5 ⟨⟨61440000000,64000000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14561_14587 : f5_14561_14587.accept 5 ⟨⟨61440000000,64000000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14561 done_p5_14576 (by decide +kernel)
theorem done_p5_14592 : p5_14592.accept 5 ⟨⟨64000000000,66560000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14607 : p5_14607.accept 5 ⟨⟨64000000000,66560000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14592_14618 : f5_14592_14618.accept 5 ⟨⟨64000000000,66560000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14592 done_p5_14607 (by decide +kernel)
theorem done_f5_14561_14618 : f5_14561_14618.accept 5 ⟨⟨61440000000,66560000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14561_14587 done_f5_14592_14618 (by decide +kernel)
theorem done_f5_14498_14618 : f5_14498_14618.accept 5 ⟨⟨61440000000,66560000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14498_14555 done_f5_14561_14618 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
