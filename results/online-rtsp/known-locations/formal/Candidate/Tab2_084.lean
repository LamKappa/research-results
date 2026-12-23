import Candidate.Sheet2_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_9575 : p2_9575.accept 2 ⟨⟨122880000000,133120000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9590 : p2_9590.accept 2 ⟨⟨122880000000,133120000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9575_9601 : f2_9575_9601.accept 2 ⟨⟨122880000000,133120000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9575 done_p2_9590 (by decide +kernel)
theorem done_p2_9606 : p2_9606.accept 2 ⟨⟨133120000000,143360000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9575_9618 : f2_9575_9618.accept 2 ⟨⟨122880000000,143360000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9575_9601 done_p2_9606 (by decide +kernel)
theorem done_p2_9626 : p2_9626.accept 2 ⟨⟨122880000000,128000000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9645 : p2_9645.accept 2 ⟨⟨128000000000,133120000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9626_9653 : f2_9626_9653.accept 2 ⟨⟨122880000000,133120000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9626 done_p2_9645 (by decide +kernel)
theorem done_p2_9660 : p2_9660.accept 2 ⟨⟨122880000000,128000000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9681 : p2_9681.accept 2 ⟨⟨128000000000,133120000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9660_9686 : f2_9660_9686.accept 2 ⟨⟨122880000000,133120000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_9660 done_p2_9681 (by decide +kernel)
theorem done_f2_9626_9686 : f2_9626_9686.accept 2 ⟨⟨122880000000,133120000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9626_9653 done_f2_9660_9686 (by decide +kernel)
theorem done_p2_9691 : p2_9691.accept 2 ⟨⟨133120000000,143360000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9626_9705 : f2_9626_9705.accept 2 ⟨⟨122880000000,143360000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9626_9686 done_p2_9691 (by decide +kernel)
theorem done_f2_9575_9705 : f2_9575_9705.accept 2 ⟨⟨122880000000,143360000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_9575_9618 done_f2_9626_9705 (by decide +kernel)
theorem done_p2_9710 : p2_9710.accept 2 ⟨⟨143360000000,163840000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9575_9726 : f2_9575_9726.accept 2 ⟨⟨122880000000,163840000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9575_9705 done_p2_9710 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
