import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_8702 : p3_8702.accept 3 ⟨⟨46080000000,48640000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8717 : p3_8717.accept 3 ⟨⟨46080000000,48640000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8702_8728 : f3_8702_8728.accept 3 ⟨⟨46080000000,48640000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8702 done_p3_8717 (by decide +kernel)
theorem done_p3_8733 : p3_8733.accept 3 ⟨⟨48640000000,51200000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8756 : p3_8756.accept 3 ⟨⟨48640000000,51200000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8733_8767 : f3_8733_8767.accept 3 ⟨⟨48640000000,51200000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8733 done_p3_8756 (by decide +kernel)
theorem done_f3_8702_8767 : f3_8702_8767.accept 3 ⟨⟨46080000000,51200000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8702_8728 done_f3_8733_8767 (by decide +kernel)
theorem done_p3_8773 : p3_8773.accept 3 ⟨⟨46080000000,48640000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8798 : p3_8798.accept 3 ⟨⟨48640000000,51200000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8773_8820 : f3_8773_8820.accept 3 ⟨⟨46080000000,51200000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8773 done_p3_8798 (by decide +kernel)
theorem done_f3_8702_8820 : f3_8702_8820.accept 3 ⟨⟨46080000000,51200000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_8702_8767 done_f3_8773_8820 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
