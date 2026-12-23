import Candidate.Sheet5_14
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_25553 : p5_25553.accept 5 ⟨⟨122880000000,128000000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25568 : p5_25568.accept 5 ⟨⟨122880000000,128000000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25553_25579 : f5_25553_25579.accept 5 ⟨⟨122880000000,128000000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25553 done_p5_25568 (by decide +kernel)
theorem done_p5_25584 : p5_25584.accept 5 ⟨⟨128000000000,133120000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25599 : p5_25599.accept 5 ⟨⟨128000000000,133120000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25584_25610 : f5_25584_25610.accept 5 ⟨⟨128000000000,133120000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25584 done_p5_25599 (by decide +kernel)
theorem done_f5_25553_25610 : f5_25553_25610.accept 5 ⟨⟨122880000000,133120000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25553_25579 done_f5_25584_25610 (by decide +kernel)
theorem done_p5_25616 : p5_25616.accept 5 ⟨⟨122880000000,128000000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25631 : p5_25631.accept 5 ⟨⟨122880000000,128000000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25616_25642 : f5_25616_25642.accept 5 ⟨⟨122880000000,128000000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25616 done_p5_25631 (by decide +kernel)
theorem done_p5_25647 : p5_25647.accept 5 ⟨⟨128000000000,133120000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25662 : p5_25662.accept 5 ⟨⟨128000000000,133120000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25647_25673 : f5_25647_25673.accept 5 ⟨⟨128000000000,133120000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25647 done_p5_25662 (by decide +kernel)
theorem done_f5_25616_25673 : f5_25616_25673.accept 5 ⟨⟨122880000000,133120000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25616_25642 done_f5_25647_25673 (by decide +kernel)
theorem done_f5_25553_25673 : f5_25553_25673.accept 5 ⟨⟨122880000000,133120000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_25553_25610 done_f5_25616_25673 (by decide +kernel)
theorem done_p5_25678 : p5_25678.accept 5 ⟨⟨133120000000,143360000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_25693 : p5_25693.accept 5 ⟨⟨133120000000,143360000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_25678_25708 : f5_25678_25708.accept 5 ⟨⟨133120000000,143360000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_25678 done_p5_25693 (by decide +kernel)
theorem done_f5_25553_25708 : f5_25553_25708.accept 5 ⟨⟨122880000000,143360000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_25553_25673 done_f5_25678_25708 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
