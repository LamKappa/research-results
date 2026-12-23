import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_10704 : p3_10704.accept 3 ⟨⟨71680000000,74240000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10719 : p3_10719.accept 3 ⟨⟨74240000000,76800000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10704_10732 : f3_10704_10732.accept 3 ⟨⟨71680000000,76800000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10704 done_p3_10719 (by decide +kernel)
theorem done_p3_10737 : p3_10737.accept 3 ⟨⟨71680000000,74240000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10754 : p3_10754.accept 3 ⟨⟨74240000000,76800000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10737_10767 : f3_10737_10767.accept 3 ⟨⟨71680000000,76800000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10737 done_p3_10754 (by decide +kernel)
theorem done_f3_10704_10767 : f3_10704_10767.accept 3 ⟨⟨71680000000,76800000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10704_10732 done_f3_10737_10767 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
