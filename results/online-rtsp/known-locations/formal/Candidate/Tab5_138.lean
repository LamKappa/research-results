import Candidate.Sheet5_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_17680 : p5_17680.accept 5 ⟨⟨71680000000,76800000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17695 : p5_17695.accept 5 ⟨⟨71680000000,76800000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17680_17706 : f5_17680_17706.accept 5 ⟨⟨71680000000,76800000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17680 done_p5_17695 (by decide +kernel)
theorem done_p5_17711 : p5_17711.accept 5 ⟨⟨76800000000,81920000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17726 : p5_17726.accept 5 ⟨⟨76800000000,81920000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17711_17737 : f5_17711_17737.accept 5 ⟨⟨76800000000,81920000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17711 done_p5_17726 (by decide +kernel)
theorem done_f5_17680_17737 : f5_17680_17737.accept 5 ⟨⟨71680000000,81920000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17680_17706 done_f5_17711_17737 (by decide +kernel)
theorem done_p5_17743 : p5_17743.accept 5 ⟨⟨71680000000,76800000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17758 : p5_17758.accept 5 ⟨⟨71680000000,76800000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17743_17769 : f5_17743_17769.accept 5 ⟨⟨71680000000,76800000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17743 done_p5_17758 (by decide +kernel)
theorem done_p5_17774 : p5_17774.accept 5 ⟨⟨76800000000,81920000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_17789 : p5_17789.accept 5 ⟨⟨76800000000,81920000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_17774_17800 : f5_17774_17800.accept 5 ⟨⟨76800000000,81920000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_17774 done_p5_17789 (by decide +kernel)
theorem done_f5_17743_17800 : f5_17743_17800.accept 5 ⟨⟨71680000000,81920000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_17743_17769 done_f5_17774_17800 (by decide +kernel)
theorem done_f5_17680_17800 : f5_17680_17800.accept 5 ⟨⟨71680000000,81920000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_17680_17737 done_f5_17743_17800 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
