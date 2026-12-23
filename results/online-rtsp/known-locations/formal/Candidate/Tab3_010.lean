import Candidate.Sheet3_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_1213 : p3_1213.accept 3 ⟨⟨10240000000,15360000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1228 : p3_1228.accept 3 ⟨⟨10240000000,15360000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1213_1239 : f3_1213_1239.accept 3 ⟨⟨10240000000,15360000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1213 done_p3_1228 (by decide +kernel)
theorem done_p3_1244 : p3_1244.accept 3 ⟨⟨15360000000,20480000000⟩,⟨143360000000,148480000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1259 : p3_1259.accept 3 ⟨⟨15360000000,20480000000⟩,⟨148480000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1244_1270 : f3_1244_1270.accept 3 ⟨⟨15360000000,20480000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1244 done_p3_1259 (by decide +kernel)
theorem done_f3_1213_1270 : f3_1213_1270.accept 3 ⟨⟨10240000000,20480000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1213_1239 done_f3_1244_1270 (by decide +kernel)
theorem done_p3_1276 : p3_1276.accept 3 ⟨⟨10240000000,15360000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1291 : p3_1291.accept 3 ⟨⟨10240000000,15360000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1276_1302 : f3_1276_1302.accept 3 ⟨⟨10240000000,15360000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1276 done_p3_1291 (by decide +kernel)
theorem done_p3_1307 : p3_1307.accept 3 ⟨⟨15360000000,20480000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1322 : p3_1322.accept 3 ⟨⟨15360000000,20480000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1307_1333 : f3_1307_1333.accept 3 ⟨⟨15360000000,20480000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1307 done_p3_1322 (by decide +kernel)
theorem done_f3_1276_1333 : f3_1276_1333.accept 3 ⟨⟨10240000000,20480000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1276_1302 done_f3_1307_1333 (by decide +kernel)
theorem done_f3_1213_1333 : f3_1213_1333.accept 3 ⟨⟨10240000000,20480000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1213_1270 done_f3_1276_1333 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
