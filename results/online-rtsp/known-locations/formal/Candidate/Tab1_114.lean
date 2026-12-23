import Candidate.Sheet1_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_13853 : p1_13853.accept 1 ⟨⟨122880000000,133120000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13868 : p1_13868.accept 1 ⟨⟨122880000000,133120000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13853_13877 : f1_13853_13877.accept 1 ⟨⟨122880000000,133120000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_13853 done_p1_13868 (by decide +kernel)
theorem done_p1_13882 : p1_13882.accept 1 ⟨⟨133120000000,143360000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13853_13900 : f1_13853_13900.accept 1 ⟨⟨122880000000,143360000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13853_13877 done_p1_13882 (by decide +kernel)
theorem done_p1_13906 : p1_13906.accept 1 ⟨⟨122880000000,133120000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_13929 : p1_13929.accept 1 ⟨⟨133120000000,143360000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13906_13939 : f1_13906_13939.accept 1 ⟨⟨122880000000,143360000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_13906 done_p1_13929 (by decide +kernel)
theorem done_f1_13853_13939 : f1_13853_13939.accept 1 ⟨⟨122880000000,143360000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_13853_13900 done_f1_13906_13939 (by decide +kernel)
theorem done_p1_13945 : p1_13945.accept 1 ⟨⟨143360000000,163840000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_13853_13960 : f1_13853_13960.accept 1 ⟨⟨122880000000,163840000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_13853_13939 done_p1_13945 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
