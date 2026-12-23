import Candidate.Sheet2_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_2734 : p2_2734.accept 2 ⟨⟨71680000000,76800000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2762 : p2_2762.accept 2 ⟨⟨71680000000,74240000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2776 : p2_2776.accept 2 ⟨⟨74240000000,76800000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2762_2788 : f2_2762_2788.accept 2 ⟨⟨71680000000,76800000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2762 done_p2_2776 (by decide +kernel)
theorem done_f2_2734_2788 : f2_2734_2788.accept 2 ⟨⟨71680000000,76800000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_2734 done_f2_2762_2788 (by decide +kernel)
theorem done_p2_2794 : p2_2794.accept 2 ⟨⟨76800000000,79360000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_2817 : p2_2817.accept 2 ⟨⟨79360000000,81920000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2794_2828 : f2_2794_2828.accept 2 ⟨⟨76800000000,81920000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_2794 done_p2_2817 (by decide +kernel)
theorem done_p2_2833 : p2_2833.accept 2 ⟨⟨76800000000,81920000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_2794_2851 : f2_2794_2851.accept 2 ⟨⟨76800000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_2794_2828 done_p2_2833 (by decide +kernel)
theorem done_f2_2734_2851 : f2_2734_2851.accept 2 ⟨⟨71680000000,81920000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_2734_2788 done_f2_2794_2851 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
