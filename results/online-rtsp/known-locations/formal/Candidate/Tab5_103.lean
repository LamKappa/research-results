import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_13065 : p5_13065.accept 5 ⟨⟨66560000000,69120000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13080 : p5_13080.accept 5 ⟨⟨66560000000,69120000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13065_13091 : f5_13065_13091.accept 5 ⟨⟨66560000000,69120000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13065 done_p5_13080 (by decide +kernel)
theorem done_p5_13096 : p5_13096.accept 5 ⟨⟨69120000000,71680000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13111 : p5_13111.accept 5 ⟨⟨69120000000,71680000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13096_13122 : f5_13096_13122.accept 5 ⟨⟨69120000000,71680000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13096 done_p5_13111 (by decide +kernel)
theorem done_f5_13065_13122 : f5_13065_13122.accept 5 ⟨⟨66560000000,71680000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13065_13091 done_f5_13096_13122 (by decide +kernel)
theorem done_p5_13128 : p5_13128.accept 5 ⟨⟨66560000000,69120000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13143 : p5_13143.accept 5 ⟨⟨66560000000,69120000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13128_13154 : f5_13128_13154.accept 5 ⟨⟨66560000000,69120000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13128 done_p5_13143 (by decide +kernel)
theorem done_p5_13159 : p5_13159.accept 5 ⟨⟨69120000000,71680000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13174 : p5_13174.accept 5 ⟨⟨69120000000,71680000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13159_13185 : f5_13159_13185.accept 5 ⟨⟨69120000000,71680000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13159 done_p5_13174 (by decide +kernel)
theorem done_f5_13128_13185 : f5_13128_13185.accept 5 ⟨⟨66560000000,71680000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13128_13154 done_f5_13159_13185 (by decide +kernel)
theorem done_f5_13065_13185 : f5_13065_13185.accept 5 ⟨⟨66560000000,71680000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_13065_13122 done_f5_13128_13185 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
