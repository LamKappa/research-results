import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_7434 : p4_7434.accept 4 ⟨⟨76800000000,79360000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7459 : p4_7459.accept 4 ⟨⟨79360000000,81920000000⟩,⟨143360000000,145920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7472 : p4_7472.accept 4 ⟨⟨79360000000,81920000000⟩,⟨145920000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7459_7483 : f4_7459_7483.accept 4 ⟨⟨79360000000,81920000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7459 done_p4_7472 (by decide +kernel)
theorem done_f4_7434_7483 : f4_7434_7483.accept 4 ⟨⟨76800000000,81920000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7434 done_f4_7459_7483 (by decide +kernel)
theorem done_p4_7489 : p4_7489.accept 4 ⟨⟨76800000000,79360000000⟩,⟨148480000000,151040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7507 : p4_7507.accept 4 ⟨⟨76800000000,79360000000⟩,⟨151040000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7489_7519 : f4_7489_7519.accept 4 ⟨⟨76800000000,79360000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7489 done_p4_7507 (by decide +kernel)
theorem done_p4_7524 : p4_7524.accept 4 ⟨⟨79360000000,81920000000⟩,⟨148480000000,151040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7538 : p4_7538.accept 4 ⟨⟨79360000000,81920000000⟩,⟨151040000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7524_7554 : f4_7524_7554.accept 4 ⟨⟨79360000000,81920000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7524 done_p4_7538 (by decide +kernel)
theorem done_f4_7489_7554 : f4_7489_7554.accept 4 ⟨⟨76800000000,81920000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_7489_7519 done_f4_7524_7554 (by decide +kernel)
theorem done_f4_7434_7554 : f4_7434_7554.accept 4 ⟨⟨76800000000,81920000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7434_7483 done_f4_7489_7554 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
