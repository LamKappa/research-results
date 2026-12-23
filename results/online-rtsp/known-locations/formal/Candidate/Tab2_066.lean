import Candidate.Sheet2_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_7632 : p2_7632.accept 2 ⟨⟨112640000000,117760000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7647 : p2_7647.accept 2 ⟨⟨112640000000,117760000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7632_7658 : f2_7632_7658.accept 2 ⟨⟨112640000000,117760000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7632 done_p2_7647 (by decide +kernel)
theorem done_p2_7663 : p2_7663.accept 2 ⟨⟨117760000000,122880000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7632_7685 : f2_7632_7685.accept 2 ⟨⟨112640000000,122880000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7632_7658 done_p2_7663 (by decide +kernel)
theorem done_p2_7691 : p2_7691.accept 2 ⟨⟨112640000000,117760000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7706 : p2_7706.accept 2 ⟨⟨112640000000,117760000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7691_7721 : f2_7691_7721.accept 2 ⟨⟨112640000000,117760000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7691 done_p2_7706 (by decide +kernel)
theorem done_p2_7726 : p2_7726.accept 2 ⟨⟨117760000000,122880000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_7741 : p2_7741.accept 2 ⟨⟨117760000000,122880000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_7726_7752 : f2_7726_7752.accept 2 ⟨⟨117760000000,122880000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_7726 done_p2_7741 (by decide +kernel)
theorem done_f2_7691_7752 : f2_7691_7752.accept 2 ⟨⟨112640000000,122880000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_7691_7721 done_f2_7726_7752 (by decide +kernel)
theorem done_f2_7632_7752 : f2_7632_7752.accept 2 ⟨⟨112640000000,122880000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_7632_7685 done_f2_7691_7752 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
