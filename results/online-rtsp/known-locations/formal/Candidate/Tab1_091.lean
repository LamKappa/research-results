import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_11090 : p1_11090.accept 1 ⟨⟨122880000000,133120000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11101 : p1_11101.accept 1 ⟨⟨133120000000,143360000000⟩,⟨0,5120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11106 : p1_11106.accept 1 ⟨⟨133120000000,138240000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11130 : p1_11130.accept 1 ⟨⟨138240000000,143360000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11106_11133 : f1_11106_11133.accept 1 ⟨⟨133120000000,143360000000⟩,⟨5120000000,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11106 done_p1_11130 (by decide +kernel)
theorem done_f1_11101_11133 : f1_11101_11133.accept 1 ⟨⟨133120000000,143360000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11101 done_f1_11106_11133 (by decide +kernel)
theorem done_f1_11090_11133 : f1_11090_11133.accept 1 ⟨⟨122880000000,143360000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_11090 done_f1_11101_11133 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
