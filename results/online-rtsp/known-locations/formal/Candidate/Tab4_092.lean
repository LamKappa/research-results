import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_12001 : p4_12001.accept 4 ⟨⟨81920000000,102400000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12015 : p4_12015.accept 4 ⟨⟨81920000000,102400000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12001_12035 : f4_12001_12035.accept 4 ⟨⟨81920000000,102400000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12001 done_p4_12015 (by decide +kernel)
theorem done_p4_12040 : p4_12040.accept 4 ⟨⟨102400000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12001_12054 : f4_12001_12054.accept 4 ⟨⟨81920000000,122880000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12001_12035 done_p4_12040 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
