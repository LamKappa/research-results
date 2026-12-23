import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_10498 : p4_10498.accept 4 ⟨⟨71680000000,76800000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10518 : p4_10518.accept 4 ⟨⟨76800000000,81920000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10538 : p4_10538.accept 4 ⟨⟨76800000000,81920000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10518_10546 : f4_10518_10546.accept 4 ⟨⟨76800000000,81920000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10518 done_p4_10538 (by decide +kernel)
theorem done_f4_10498_10546 : f4_10498_10546.accept 4 ⟨⟨71680000000,81920000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10498 done_f4_10518_10546 (by decide +kernel)
theorem done_p4_10552 : p4_10552.accept 4 ⟨⟨71680000000,76800000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10567 : p4_10567.accept 4 ⟨⟨71680000000,76800000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10552_10578 : f4_10552_10578.accept 4 ⟨⟨71680000000,76800000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10552 done_p4_10567 (by decide +kernel)
theorem done_p4_10582 : p4_10582.accept 4 ⟨⟨76800000000,81920000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10552_10597 : f4_10552_10597.accept 4 ⟨⟨71680000000,81920000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_10552_10578 done_p4_10582 (by decide +kernel)
theorem done_f4_10498_10597 : f4_10498_10597.accept 4 ⟨⟨71680000000,81920000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_10498_10546 done_f4_10552_10597 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
