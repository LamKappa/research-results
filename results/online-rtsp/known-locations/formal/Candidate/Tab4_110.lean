import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_14319 : p4_14319.accept 4 ⟨⟨87040000000,89600000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14334 : p4_14334.accept 4 ⟨⟨89600000000,92160000000⟩,⟨143360000000,145920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14355 : p4_14355.accept 4 ⟨⟨89600000000,90880000000⟩,⟨145920000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14378 : p4_14378.accept 4 ⟨⟨90880000000,92160000000⟩,⟨145920000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14355_14379 : f4_14355_14379.accept 4 ⟨⟨89600000000,92160000000⟩,⟨145920000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14355 done_p4_14378 (by decide +kernel)
theorem done_f4_14334_14379 : f4_14334_14379.accept 4 ⟨⟨89600000000,92160000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14334 done_f4_14355_14379 (by decide +kernel)
theorem done_f4_14319_14379 : f4_14319_14379.accept 4 ⟨⟨87040000000,92160000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14319 done_f4_14334_14379 (by decide +kernel)
theorem done_p4_14384 : p4_14384.accept 4 ⟨⟨87040000000,89600000000⟩,⟨148480000000,151040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14410 : p4_14410.accept 4 ⟨⟨87040000000,89600000000⟩,⟨151040000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14384_14431 : f4_14384_14431.accept 4 ⟨⟨87040000000,89600000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14384 done_p4_14410 (by decide +kernel)
theorem done_p4_14435 : p4_14435.accept 4 ⟨⟨89600000000,92160000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14384_14446 : f4_14384_14446.accept 4 ⟨⟨87040000000,92160000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14384_14431 done_p4_14435 (by decide +kernel)
theorem done_f4_14319_14446 : f4_14319_14446.accept 4 ⟨⟨87040000000,92160000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14319_14379 done_f4_14384_14446 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
