import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_13904 : p4_13904.accept 4 ⟨⟨81920000000,84480000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13924 : p4_13924.accept 4 ⟨⟨84480000000,87040000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13904_13940 : f4_13904_13940.accept 4 ⟨⟨81920000000,87040000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13904 done_p4_13924 (by decide +kernel)
theorem done_p4_13945 : p4_13945.accept 4 ⟨⟨81920000000,84480000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13964 : p4_13964.accept 4 ⟨⟨84480000000,87040000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13945_13975 : f4_13945_13975.accept 4 ⟨⟨81920000000,87040000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13945 done_p4_13964 (by decide +kernel)
theorem done_f4_13904_13975 : f4_13904_13975.accept 4 ⟨⟨81920000000,87040000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13904_13940 done_f4_13945_13975 (by decide +kernel)
theorem done_p4_13982 : p4_13982.accept 4 ⟨⟨87040000000,89600000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14008 : p4_14008.accept 4 ⟨⟨89600000000,92160000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13982_14017 : f4_13982_14017.accept 4 ⟨⟨87040000000,92160000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13982 done_p4_14008 (by decide +kernel)
theorem done_p4_14023 : p4_14023.accept 4 ⟨⟨87040000000,89600000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14043 : p4_14043.accept 4 ⟨⟨89600000000,92160000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14023_14056 : f4_14023_14056.accept 4 ⟨⟨87040000000,92160000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14023 done_p4_14043 (by decide +kernel)
theorem done_f4_13982_14056 : f4_13982_14056.accept 4 ⟨⟨87040000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13982_14017 done_f4_14023_14056 (by decide +kernel)
theorem done_f4_13904_14056 : f4_13904_14056.accept 4 ⟨⟨81920000000,92160000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_13904_13975 done_f4_13982_14056 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
