import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_13424 : p3_13424.accept 3 ⟨⟨61440000000,66560000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13437 : p3_13437.accept 3 ⟨⟨61440000000,66560000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13424_13448 : f3_13424_13448.accept 3 ⟨⟨61440000000,66560000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13424 done_p3_13437 (by decide +kernel)
theorem done_p3_13453 : p3_13453.accept 3 ⟨⟨66560000000,71680000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13468 : p3_13468.accept 3 ⟨⟨66560000000,71680000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13453_13479 : f3_13453_13479.accept 3 ⟨⟨66560000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13453 done_p3_13468 (by decide +kernel)
theorem done_f3_13424_13479 : f3_13424_13479.accept 3 ⟨⟨61440000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13424_13448 done_f3_13453_13479 (by decide +kernel)
theorem done_p3_13485 : p3_13485.accept 3 ⟨⟨61440000000,66560000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13498 : p3_13498.accept 3 ⟨⟨61440000000,66560000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13485_13509 : f3_13485_13509.accept 3 ⟨⟨61440000000,66560000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13485 done_p3_13498 (by decide +kernel)
theorem done_p3_13513 : p3_13513.accept 3 ⟨⟨66560000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13485_13534 : f3_13485_13534.accept 3 ⟨⟨61440000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_13485_13509 done_p3_13513 (by decide +kernel)
theorem done_f3_13424_13534 : f3_13424_13534.accept 3 ⟨⟨61440000000,71680000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13424_13479 done_f3_13485_13534 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
