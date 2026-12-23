import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_25890 : p5_25890.accept 5 ⟨⟨122880000000,128000000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25899 : p5_25899.accept 5 ⟨⟨128000000000,133120000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25890_25919 : f5_25890_25919.accept 5 ⟨⟨122880000000,133120000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_25890 done_p5_25899 (by decide +kernel)
theorem done_p5_25923 : p5_25923.accept 5 ⟨⟨122880000000,133120000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25890_25938 : f5_25890_25938.accept 5 ⟨⟨122880000000,133120000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25890_25919 done_p5_25923 (by decide +kernel)
theorem done_p5_25947 : p5_25947.accept 5 ⟨⟨133120000000,138240000000⟩,⟨286720000000,291840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25964 : p5_25964.accept 5 ⟨⟨133120000000,138240000000⟩,⟨291840000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25947_25975 : f5_25947_25975.accept 5 ⟨⟨133120000000,138240000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25947 done_p5_25964 (by decide +kernel)
theorem done_p5_25978 : p5_25978.accept 5 ⟨⟨138240000000,143360000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25947_25982 : f5_25947_25982.accept 5 ⟨⟨133120000000,143360000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25947_25975 done_p5_25978 (by decide +kernel)
theorem done_p5_25988 : p5_25988.accept 5 ⟨⟨133120000000,138240000000⟩,⟨296960000000,302080000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_26011 : p5_26011.accept 5 ⟨⟨133120000000,138240000000⟩,⟨302080000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25988_26020 : f5_25988_26020.accept 5 ⟨⟨133120000000,138240000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25988 done_p5_26011 (by decide +kernel)
theorem done_p5_26023 : p5_26023.accept 5 ⟨⟨138240000000,143360000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25988_26027 : f5_25988_26027.accept 5 ⟨⟨133120000000,143360000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25988_26020 done_p5_26023 (by decide +kernel)
theorem done_f5_25947_26027 : f5_25947_26027.accept 5 ⟨⟨133120000000,143360000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25947_25982 done_f5_25988_26027 (by decide +kernel)
theorem done_f5_25890_26027 : f5_25890_26027.accept 5 ⟨⟨122880000000,143360000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25890_25938 done_f5_25947_26027 (by decide +kernel)
theorem done_p5_26032 : p5_26032.accept 5 ⟨⟨122880000000,143360000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25890_26052 : f5_25890_26052.accept 5 ⟨⟨122880000000,143360000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25890_26027 done_p5_26032 (by decide +kernel)
theorem done_p5_26055 : p5_26055.accept 5 ⟨⟨143360000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25890_26063 : f5_25890_26063.accept 5 ⟨⟨122880000000,163840000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25890_26052 done_p5_26055 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
