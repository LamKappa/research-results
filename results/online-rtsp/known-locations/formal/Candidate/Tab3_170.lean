import Candidate.Sheet3_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_21526 : p3_21526.accept 3 ⟨⟨122880000000,133120000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21552 : p3_21552.accept 3 ⟨⟨133120000000,138240000000⟩,⟨286720000000,291840000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21566 : p3_21566.accept 3 ⟨⟨133120000000,138240000000⟩,⟨291840000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21552_21577 : f3_21552_21577.accept 3 ⟨⟨133120000000,138240000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21552 done_p3_21566 (by decide +kernel)
theorem done_p3_21580 : p3_21580.accept 3 ⟨⟨138240000000,143360000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21552_21584 : f3_21552_21584.accept 3 ⟨⟨133120000000,143360000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_21552_21577 done_p3_21580 (by decide +kernel)
theorem done_p3_21590 : p3_21590.accept 3 ⟨⟨133120000000,138240000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21609 : p3_21609.accept 3 ⟨⟨138240000000,143360000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21590_21613 : f3_21590_21613.accept 3 ⟨⟨133120000000,143360000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_21590 done_p3_21609 (by decide +kernel)
theorem done_f3_21552_21613 : f3_21552_21613.accept 3 ⟨⟨133120000000,143360000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_21552_21584 done_f3_21590_21613 (by decide +kernel)
theorem done_f3_21526_21613 : f3_21526_21613.accept 3 ⟨⟨122880000000,143360000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_21526 done_f3_21552_21613 (by decide +kernel)
theorem done_p3_21617 : p3_21617.accept 3 ⟨⟨122880000000,133120000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21634 : p3_21634.accept 3 ⟨⟨133120000000,143360000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21617_21656 : f3_21617_21656.accept 3 ⟨⟨122880000000,143360000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_21617 done_p3_21634 (by decide +kernel)
theorem done_f3_21526_21656 : f3_21526_21656.accept 3 ⟨⟨122880000000,143360000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_21526_21613 done_f3_21617_21656 (by decide +kernel)
theorem done_p3_21662 : p3_21662.accept 3 ⟨⟨143360000000,163840000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_21678 : p3_21678.accept 3 ⟨⟨143360000000,163840000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_21662_21689 : f3_21662_21689.accept 3 ⟨⟨143360000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_21662 done_p3_21678 (by decide +kernel)
theorem done_f3_21526_21689 : f3_21526_21689.accept 3 ⟨⟨122880000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_21526_21656 done_f3_21662_21689 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
