import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_9991 : p0_9991.accept 0 ⟨⟨143360000000,148480000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9994 : p0_9994.accept 0 ⟨⟨148480000000,151040000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_9997 : p0_9997.accept 0 ⟨⟨151040000000,152320000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10000 : p0_10000.accept 0 ⟨⟨152320000000,153600000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9997_10024 : f0_9997_10024.accept 0 ⟨⟨151040000000,153600000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9997 done_p0_10000 (by decide +kernel)
theorem done_p0_10028 : p0_10028.accept 0 ⟨⟨151040000000,153600000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_9997_10051 : f0_9997_10051.accept 0 ⟨⟨151040000000,153600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9997_10024 done_p0_10028 (by decide +kernel)
theorem done_f0_9994_10051 : f0_9994_10051.accept 0 ⟨⟨148480000000,153600000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9994 done_f0_9997_10051 (by decide +kernel)
theorem done_p0_10055 : p0_10055.accept 0 ⟨⟨148480000000,151040000000⟩,⟨25600000000,28160000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10082 : p0_10082.accept 0 ⟨⟨148480000000,151040000000⟩,⟨28160000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10055_10103 : f0_10055_10103.accept 0 ⟨⟨148480000000,151040000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10055 done_p0_10082 (by decide +kernel)
theorem done_p0_10104 : p0_10104.accept 0 ⟨⟨151040000000,153600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10055_10104 : f0_10055_10104.accept 0 ⟨⟨148480000000,153600000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10055_10103 done_p0_10104 (by decide +kernel)
theorem done_f0_9994_10104 : f0_9994_10104.accept 0 ⟨⟨148480000000,153600000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_9994_10051 done_f0_10055_10104 (by decide +kernel)
theorem done_f0_9991_10104 : f0_9991_10104.accept 0 ⟨⟨143360000000,153600000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_9991 done_f0_9994_10104 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
