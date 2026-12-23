import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_21595 : p4_21595.accept 4 ⟨⟨133120000000,135680000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21619 : p4_21619.accept 4 ⟨⟨135680000000,138240000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21595_21636 : f4_21595_21636.accept 4 ⟨⟨133120000000,138240000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_21595 done_p4_21619 (by decide +kernel)
theorem done_p4_21642 : p4_21642.accept 4 ⟨⟨133120000000,135680000000⟩,⟨199680000000,202240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21659 : p4_21659.accept 4 ⟨⟨133120000000,135680000000⟩,⟨202240000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21642_21670 : f4_21642_21670.accept 4 ⟨⟨133120000000,135680000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21642 done_p4_21659 (by decide +kernel)
theorem done_p4_21675 : p4_21675.accept 4 ⟨⟨135680000000,138240000000⟩,⟨199680000000,202240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21690 : p4_21690.accept 4 ⟨⟨135680000000,138240000000⟩,⟨202240000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21675_21701 : f4_21675_21701.accept 4 ⟨⟨135680000000,138240000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21675 done_p4_21690 (by decide +kernel)
theorem done_f4_21642_21701 : f4_21642_21701.accept 4 ⟨⟨133120000000,138240000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21642_21670 done_f4_21675_21701 (by decide +kernel)
theorem done_f4_21595_21701 : f4_21595_21701.accept 4 ⟨⟨133120000000,138240000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_21595_21636 done_f4_21642_21701 (by decide +kernel)
theorem done_p4_21706 : p4_21706.accept 4 ⟨⟨138240000000,143360000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21725 : p4_21725.accept 4 ⟨⟨138240000000,143360000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21706_21742 : f4_21706_21742.accept 4 ⟨⟨138240000000,143360000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21706 done_p4_21725 (by decide +kernel)
theorem done_f4_21595_21742 : f4_21595_21742.accept 4 ⟨⟨133120000000,143360000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_21595_21701 done_f4_21706_21742 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
