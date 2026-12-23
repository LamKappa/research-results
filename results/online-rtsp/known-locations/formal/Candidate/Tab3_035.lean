import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_4446 : p3_4446.accept 3 ⟨⟨20480000000,25600000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4461 : p3_4461.accept 3 ⟨⟨20480000000,25600000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4446_4472 : f3_4446_4472.accept 3 ⟨⟨20480000000,25600000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4446 done_p3_4461 (by decide +kernel)
theorem done_p3_4477 : p3_4477.accept 3 ⟨⟨25600000000,30720000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4492 : p3_4492.accept 3 ⟨⟨25600000000,30720000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4477_4503 : f3_4477_4503.accept 3 ⟨⟨25600000000,30720000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4477 done_p3_4492 (by decide +kernel)
theorem done_f3_4446_4503 : f3_4446_4503.accept 3 ⟨⟨20480000000,30720000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4446_4472 done_f3_4477_4503 (by decide +kernel)
theorem done_p3_4509 : p3_4509.accept 3 ⟨⟨20480000000,25600000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4524 : p3_4524.accept 3 ⟨⟨20480000000,25600000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4509_4535 : f3_4509_4535.accept 3 ⟨⟨20480000000,25600000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4509 done_p3_4524 (by decide +kernel)
theorem done_p3_4540 : p3_4540.accept 3 ⟨⟨25600000000,30720000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4555 : p3_4555.accept 3 ⟨⟨25600000000,30720000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4540_4566 : f3_4540_4566.accept 3 ⟨⟨25600000000,30720000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4540 done_p3_4555 (by decide +kernel)
theorem done_f3_4509_4566 : f3_4509_4566.accept 3 ⟨⟨20480000000,30720000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4509_4535 done_f3_4540_4566 (by decide +kernel)
theorem done_f3_4446_4566 : f3_4446_4566.accept 3 ⟨⟨20480000000,30720000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_4446_4503 done_f3_4509_4566 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
