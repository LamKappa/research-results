import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_7348 : p3_7348.accept 3 ⟨⟨40960000000,43520000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7376 : p3_7376.accept 3 ⟨⟨43520000000,46080000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_7391 : p3_7391.accept 3 ⟨⟨43520000000,46080000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_7376_7402 : f3_7376_7402.accept 3 ⟨⟨43520000000,46080000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_7376 done_p3_7391 (by decide +kernel)
theorem done_f3_7348_7402 : f3_7348_7402.accept 3 ⟨⟨40960000000,46080000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_7348 done_f3_7376_7402 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
