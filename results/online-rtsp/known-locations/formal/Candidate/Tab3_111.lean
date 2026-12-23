import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_14240 : p3_14240.accept 3 ⟨⟨61440000000,66560000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14255 : p3_14255.accept 3 ⟨⟨66560000000,71680000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14240_14275 : f3_14240_14275.accept 3 ⟨⟨61440000000,71680000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14240 done_p3_14255 (by decide +kernel)
theorem done_p3_14279 : p3_14279.accept 3 ⟨⟨61440000000,66560000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14287 : p3_14287.accept 3 ⟨⟨66560000000,71680000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14279_14310 : f3_14279_14310.accept 3 ⟨⟨61440000000,71680000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_14279 done_p3_14287 (by decide +kernel)
theorem done_f3_14240_14310 : f3_14240_14310.accept 3 ⟨⟨61440000000,71680000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_14240_14275 done_f3_14279_14310 (by decide +kernel)
theorem done_p3_14315 : p3_14315.accept 3 ⟨⟨71680000000,81920000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_14330 : p3_14330.accept 3 ⟨⟨71680000000,81920000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_14315_14341 : f3_14315_14341.accept 3 ⟨⟨71680000000,81920000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_14315 done_p3_14330 (by decide +kernel)
theorem done_f3_14240_14341 : f3_14240_14341.accept 3 ⟨⟨61440000000,81920000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_14240_14310 done_f3_14315_14341 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
