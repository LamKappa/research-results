import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_4845 : p5_4845.accept 5 ⟨⟨20480000000,23040000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4860 : p5_4860.accept 5 ⟨⟨20480000000,23040000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4845_4871 : f5_4845_4871.accept 5 ⟨⟨20480000000,23040000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4845 done_p5_4860 (by decide +kernel)
theorem done_p5_4876 : p5_4876.accept 5 ⟨⟨23040000000,25600000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4891 : p5_4891.accept 5 ⟨⟨23040000000,25600000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4876_4902 : f5_4876_4902.accept 5 ⟨⟨23040000000,25600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4876 done_p5_4891 (by decide +kernel)
theorem done_f5_4845_4902 : f5_4845_4902.accept 5 ⟨⟨20480000000,25600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4845_4871 done_f5_4876_4902 (by decide +kernel)
theorem done_p5_4908 : p5_4908.accept 5 ⟨⟨20480000000,23040000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4923 : p5_4923.accept 5 ⟨⟨20480000000,23040000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4908_4934 : f5_4908_4934.accept 5 ⟨⟨20480000000,23040000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4908 done_p5_4923 (by decide +kernel)
theorem done_p5_4939 : p5_4939.accept 5 ⟨⟨23040000000,25600000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4954 : p5_4954.accept 5 ⟨⟨23040000000,25600000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4939_4965 : f5_4939_4965.accept 5 ⟨⟨23040000000,25600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4939 done_p5_4954 (by decide +kernel)
theorem done_f5_4908_4965 : f5_4908_4965.accept 5 ⟨⟨20480000000,25600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_4908_4934 done_f5_4939_4965 (by decide +kernel)
theorem done_f5_4845_4965 : f5_4845_4965.accept 5 ⟨⟨20480000000,25600000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_4845_4902 done_f5_4908_4965 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
