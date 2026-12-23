import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_7281 : p4_7281.accept 4 ⟨⟨71680000000,74240000000⟩,⟨143360000000,145920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7296 : p4_7296.accept 4 ⟨⟨71680000000,74240000000⟩,⟨145920000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7281_7307 : f4_7281_7307.accept 4 ⟨⟨71680000000,74240000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7281 done_p4_7296 (by decide +kernel)
theorem done_p4_7312 : p4_7312.accept 4 ⟨⟨74240000000,76800000000⟩,⟨143360000000,145920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7327 : p4_7327.accept 4 ⟨⟨74240000000,76800000000⟩,⟨145920000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7312_7338 : f4_7312_7338.accept 4 ⟨⟨74240000000,76800000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7312 done_p4_7327 (by decide +kernel)
theorem done_f4_7281_7338 : f4_7281_7338.accept 4 ⟨⟨71680000000,76800000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_7281_7307 done_f4_7312_7338 (by decide +kernel)
theorem done_p4_7344 : p4_7344.accept 4 ⟨⟨71680000000,72960000000⟩,⟨148480000000,149760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7351 : p4_7351.accept 4 ⟨⟨71680000000,72320000000⟩,⟨149760000000,151040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7374 : p4_7374.accept 4 ⟨⟨72320000000,72960000000⟩,⟨149760000000,151040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7351_7374 : f4_7351_7374.accept 4 ⟨⟨71680000000,72960000000⟩,⟨149760000000,151040000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7351 done_p4_7374 (by decide +kernel)
theorem done_f4_7344_7374 : f4_7344_7374.accept 4 ⟨⟨71680000000,72960000000⟩,⟨148480000000,151040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7344 done_f4_7351_7374 (by decide +kernel)
theorem done_p4_7377 : p4_7377.accept 4 ⟨⟨72960000000,74240000000⟩,⟨148480000000,151040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7344_7381 : f4_7344_7381.accept 4 ⟨⟨71680000000,74240000000⟩,⟨148480000000,151040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_7344_7374 done_p4_7377 (by decide +kernel)
theorem done_p4_7384 : p4_7384.accept 4 ⟨⟨71680000000,74240000000⟩,⟨151040000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7344_7404 : f4_7344_7404.accept 4 ⟨⟨71680000000,74240000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7344_7381 done_p4_7384 (by decide +kernel)
theorem done_p4_7408 : p4_7408.accept 4 ⟨⟨74240000000,76800000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7344_7427 : f4_7344_7427.accept 4 ⟨⟨71680000000,76800000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_7344_7404 done_p4_7408 (by decide +kernel)
theorem done_f4_7281_7427 : f4_7281_7427.accept 4 ⟨⟨71680000000,76800000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7281_7338 done_f4_7344_7427 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
