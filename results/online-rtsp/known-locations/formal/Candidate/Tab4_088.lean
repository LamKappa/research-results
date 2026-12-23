import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_11398 : p4_11398.accept 4 ⟨⟨71680000000,72960000000⟩,⟨276480000000,277760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11412 : p4_11412.accept 4 ⟨⟨71680000000,72960000000⟩,⟨277760000000,279040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11398_11424 : f4_11398_11424.accept 4 ⟨⟨71680000000,72960000000⟩,⟨276480000000,279040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11398 done_p4_11412 (by decide +kernel)
theorem done_p4_11427 : p4_11427.accept 4 ⟨⟨72960000000,74240000000⟩,⟨276480000000,279040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11398_11437 : f4_11398_11437.accept 4 ⟨⟨71680000000,74240000000⟩,⟨276480000000,279040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11398_11424 done_p4_11427 (by decide +kernel)
theorem done_p4_11439 : p4_11439.accept 4 ⟨⟨71680000000,74240000000⟩,⟨279040000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11398_11462 : f4_11398_11462.accept 4 ⟨⟨71680000000,74240000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_11398_11437 done_p4_11439 (by decide +kernel)
theorem done_p4_11466 : p4_11466.accept 4 ⟨⟨74240000000,76800000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11398_11477 : f4_11398_11477.accept 4 ⟨⟨71680000000,76800000000⟩,⟨276480000000,281600000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11398_11462 done_p4_11466 (by decide +kernel)
theorem done_p4_11481 : p4_11481.accept 4 ⟨⟨71680000000,74240000000⟩,⟨281600000000,284160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11500 : p4_11500.accept 4 ⟨⟨71680000000,72960000000⟩,⟨284160000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11504 : p4_11504.accept 4 ⟨⟨72960000000,74240000000⟩,⟨284160000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11500_11527 : f4_11500_11527.accept 4 ⟨⟨71680000000,74240000000⟩,⟨284160000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11500 done_p4_11504 (by decide +kernel)
theorem done_f4_11481_11527 : f4_11481_11527.accept 4 ⟨⟨71680000000,74240000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11481 done_f4_11500_11527 (by decide +kernel)
theorem done_p4_11530 : p4_11530.accept 4 ⟨⟨74240000000,76800000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11481_11552 : f4_11481_11552.accept 4 ⟨⟨71680000000,76800000000⟩,⟨281600000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11481_11527 done_p4_11530 (by decide +kernel)
theorem done_f4_11398_11552 : f4_11398_11552.accept 4 ⟨⟨71680000000,76800000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_11398_11477 done_f4_11481_11552 (by decide +kernel)
theorem done_p4_11557 : p4_11557.accept 4 ⟨⟨76800000000,81920000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11398_11573 : f4_11398_11573.accept 4 ⟨⟨71680000000,81920000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11398_11552 done_p4_11557 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
