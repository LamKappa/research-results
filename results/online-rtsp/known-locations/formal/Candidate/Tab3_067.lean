import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_8590 : p3_8590.accept 3 ⟨⟨40960000000,43520000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8610 : p3_8610.accept 3 ⟨⟨43520000000,46080000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8625 : p3_8625.accept 3 ⟨⟨43520000000,46080000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8610_8636 : f3_8610_8636.accept 3 ⟨⟨43520000000,46080000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8610 done_p3_8625 (by decide +kernel)
theorem done_f3_8590_8636 : f3_8590_8636.accept 3 ⟨⟨40960000000,46080000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_8590 done_f3_8610_8636 (by decide +kernel)
theorem done_p3_8642 : p3_8642.accept 3 ⟨⟨40960000000,43520000000⟩,⟨87040000000,89600000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8657 : p3_8657.accept 3 ⟨⟨40960000000,43520000000⟩,⟨89600000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8642_8668 : f3_8642_8668.accept 3 ⟨⟨40960000000,43520000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8642 done_p3_8657 (by decide +kernel)
theorem done_p3_8673 : p3_8673.accept 3 ⟨⟨43520000000,46080000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8642_8695 : f3_8642_8695.accept 3 ⟨⟨40960000000,46080000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8642_8668 done_p3_8673 (by decide +kernel)
theorem done_f3_8590_8695 : f3_8590_8695.accept 3 ⟨⟨40960000000,46080000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_8590_8636 done_f3_8642_8695 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
