import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_3679 : p3_3679.accept 3 ⟨⟨30720000000,33280000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3694 : p3_3694.accept 3 ⟨⟨33280000000,35840000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3679_3713 : f3_3679_3713.accept 3 ⟨⟨30720000000,35840000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3679 done_p3_3694 (by decide +kernel)
theorem done_p3_3717 : p3_3717.accept 3 ⟨⟨30720000000,35840000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3679_3740 : f3_3679_3740.accept 3 ⟨⟨30720000000,35840000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3679_3713 done_p3_3717 (by decide +kernel)
theorem done_p3_3747 : p3_3747.accept 3 ⟨⟨35840000000,38400000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3768 : p3_3768.accept 3 ⟨⟨38400000000,40960000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3747_3784 : f3_3747_3784.accept 3 ⟨⟨35840000000,40960000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3747 done_p3_3768 (by decide +kernel)
theorem done_p3_3789 : p3_3789.accept 3 ⟨⟨35840000000,38400000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_3812 : p3_3812.accept 3 ⟨⟨38400000000,40960000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_3789_3825 : f3_3789_3825.accept 3 ⟨⟨35840000000,40960000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_3789 done_p3_3812 (by decide +kernel)
theorem done_f3_3747_3825 : f3_3747_3825.accept 3 ⟨⟨35840000000,40960000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_3747_3784 done_f3_3789_3825 (by decide +kernel)
theorem done_f3_3679_3825 : f3_3679_3825.accept 3 ⟨⟨30720000000,40960000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_3679_3740 done_f3_3747_3825 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
