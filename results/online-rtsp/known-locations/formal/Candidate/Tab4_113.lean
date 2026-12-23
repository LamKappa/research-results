import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_14675 : p4_14675.accept 4 ⟨⟨92160000000,97280000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14702 : p4_14702.accept 4 ⟨⟨92160000000,94720000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14717 : p4_14717.accept 4 ⟨⟨94720000000,97280000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14702_14728 : f4_14702_14728.accept 4 ⟨⟨92160000000,97280000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14702 done_p4_14717 (by decide +kernel)
theorem done_f4_14675_14728 : f4_14675_14728.accept 4 ⟨⟨92160000000,97280000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14675 done_f4_14702_14728 (by decide +kernel)
theorem done_p4_14733 : p4_14733.accept 4 ⟨⟨97280000000,102400000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14749 : p4_14749.accept 4 ⟨⟨97280000000,102400000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14733_14771 : f4_14733_14771.accept 4 ⟨⟨97280000000,102400000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14733 done_p4_14749 (by decide +kernel)
theorem done_f4_14675_14771 : f4_14675_14771.accept 4 ⟨⟨92160000000,102400000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14675_14728 done_f4_14733_14771 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
