import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4992 : p4_4992.accept 4 ⟨⟨71680000000,74240000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5003 : p4_5003.accept 4 ⟨⟨71680000000,74240000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4992_5019 : f4_4992_5019.accept 4 ⟨⟨71680000000,74240000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4992 done_p4_5003 (by decide +kernel)
theorem done_p4_5023 : p4_5023.accept 4 ⟨⟨74240000000,76800000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4992_5034 : f4_4992_5034.accept 4 ⟨⟨71680000000,76800000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4992_5019 done_p4_5023 (by decide +kernel)
theorem done_p4_5040 : p4_5040.accept 4 ⟨⟨71680000000,74240000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5057 : p4_5057.accept 4 ⟨⟨71680000000,74240000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5040_5072 : f4_5040_5072.accept 4 ⟨⟨71680000000,74240000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5040 done_p4_5057 (by decide +kernel)
theorem done_p4_5077 : p4_5077.accept 4 ⟨⟨74240000000,76800000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5090 : p4_5090.accept 4 ⟨⟨74240000000,76800000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5077_5101 : f4_5077_5101.accept 4 ⟨⟨74240000000,76800000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5077 done_p4_5090 (by decide +kernel)
theorem done_f4_5040_5101 : f4_5040_5101.accept 4 ⟨⟨71680000000,76800000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5040_5072 done_f4_5077_5101 (by decide +kernel)
theorem done_f4_4992_5101 : f4_4992_5101.accept 4 ⟨⟨71680000000,76800000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4992_5034 done_f4_5040_5101 (by decide +kernel)
theorem done_p4_5106 : p4_5106.accept 4 ⟨⟨76800000000,81920000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5126 : p4_5126.accept 4 ⟨⟨76800000000,79360000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_5140 : p4_5140.accept 4 ⟨⟨76800000000,79360000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5126_5151 : f4_5126_5151.accept 4 ⟨⟨76800000000,79360000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5126 done_p4_5140 (by decide +kernel)
theorem done_p4_5155 : p4_5155.accept 4 ⟨⟨79360000000,81920000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_5126_5176 : f4_5126_5176.accept 4 ⟨⟨76800000000,81920000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_5126_5151 done_p4_5155 (by decide +kernel)
theorem done_f4_5106_5176 : f4_5106_5176.accept 4 ⟨⟨76800000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_5106 done_f4_5126_5176 (by decide +kernel)
theorem done_f4_4992_5176 : f4_4992_5176.accept 4 ⟨⟨71680000000,81920000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4992_5101 done_f4_5106_5176 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
