import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_5154 : p2_5154.accept 2 ⟨⟨133120000000,138240000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5174 : p2_5174.accept 2 ⟨⟨138240000000,143360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5154_5178 : f2_5154_5178.accept 2 ⟨⟨133120000000,143360000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5154 done_p2_5174 (by decide +kernel)
theorem done_p2_5183 : p2_5183.accept 2 ⟨⟨133120000000,143360000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5154_5197 : f2_5154_5197.accept 2 ⟨⟨133120000000,143360000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5154_5178 done_p2_5183 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
