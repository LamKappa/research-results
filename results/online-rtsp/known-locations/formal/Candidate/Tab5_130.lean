import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_16657 : p5_16657.accept 5 ⟨⟨71680000000,76800000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16672 : p5_16672.accept 5 ⟨⟨71680000000,76800000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16657_16683 : f5_16657_16683.accept 5 ⟨⟨71680000000,76800000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16657 done_p5_16672 (by decide +kernel)
theorem done_p5_16688 : p5_16688.accept 5 ⟨⟨76800000000,81920000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16703 : p5_16703.accept 5 ⟨⟨76800000000,81920000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16688_16714 : f5_16688_16714.accept 5 ⟨⟨76800000000,81920000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16688 done_p5_16703 (by decide +kernel)
theorem done_f5_16657_16714 : f5_16657_16714.accept 5 ⟨⟨71680000000,81920000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16657_16683 done_f5_16688_16714 (by decide +kernel)
theorem done_p5_16720 : p5_16720.accept 5 ⟨⟨71680000000,76800000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16735 : p5_16735.accept 5 ⟨⟨71680000000,76800000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16720_16746 : f5_16720_16746.accept 5 ⟨⟨71680000000,76800000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16720 done_p5_16735 (by decide +kernel)
theorem done_p5_16751 : p5_16751.accept 5 ⟨⟨76800000000,81920000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_16766 : p5_16766.accept 5 ⟨⟨76800000000,81920000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_16751_16777 : f5_16751_16777.accept 5 ⟨⟨76800000000,81920000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_16751 done_p5_16766 (by decide +kernel)
theorem done_f5_16720_16777 : f5_16720_16777.accept 5 ⟨⟨71680000000,81920000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_16720_16746 done_f5_16751_16777 (by decide +kernel)
theorem done_f5_16657_16777 : f5_16657_16777.accept 5 ⟨⟨71680000000,81920000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_16657_16714 done_f5_16720_16777 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
