import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_7686 : p0_7686.accept 0 ⟨⟨40960000000,51200000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7701 : p0_7701.accept 0 ⟨⟨51200000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7686_7713 : f0_7686_7713.accept 0 ⟨⟨40960000000,61440000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_7686 done_p0_7701 (by decide +kernel)
theorem done_p0_7717 : p0_7717.accept 0 ⟨⟨40960000000,61440000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7686_7736 : f0_7686_7736.accept 0 ⟨⟨40960000000,61440000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7686_7713 done_p0_7717 (by decide +kernel)
theorem done_p0_7741 : p0_7741.accept 0 ⟨⟨61440000000,81920000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7762 : p0_7762.accept 0 ⟨⟨61440000000,81920000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7741_7773 : f0_7741_7773.accept 0 ⟨⟨61440000000,81920000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7741 done_p0_7762 (by decide +kernel)
theorem done_f0_7686_7773 : f0_7686_7773.accept 0 ⟨⟨40960000000,81920000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7686_7736 done_f0_7741_7773 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
