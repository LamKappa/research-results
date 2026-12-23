import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_5178 : p1_5178.accept 1 ⟨⟨30720000000,35840000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5201 : p1_5201.accept 1 ⟨⟨35840000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5178_5222 : f1_5178_5222.accept 1 ⟨⟨30720000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_5178 done_p1_5201 (by decide +kernel)
theorem done_p1_5227 : p1_5227.accept 1 ⟨⟨30720000000,35840000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5247 : p1_5247.accept 1 ⟨⟨35840000000,40960000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5227_5267 : f1_5227_5267.accept 1 ⟨⟨30720000000,40960000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_5227 done_p1_5247 (by decide +kernel)
theorem done_f1_5178_5267 : f1_5178_5267.accept 1 ⟨⟨30720000000,40960000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5178_5222 done_f1_5227_5267 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
