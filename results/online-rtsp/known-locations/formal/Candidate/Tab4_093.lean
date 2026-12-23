import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_12059 : p4_12059.accept 4 ⟨⟨81920000000,92160000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12086 : p4_12086.accept 4 ⟨⟨92160000000,97280000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12102 : p4_12102.accept 4 ⟨⟨97280000000,102400000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12086_12119 : f4_12086_12119.accept 4 ⟨⟨92160000000,102400000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12086 done_p4_12102 (by decide +kernel)
theorem done_p4_12124 : p4_12124.accept 4 ⟨⟨92160000000,97280000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12144 : p4_12144.accept 4 ⟨⟨97280000000,102400000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12124_12148 : f4_12124_12148.accept 4 ⟨⟨92160000000,102400000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12124 done_p4_12144 (by decide +kernel)
theorem done_f4_12086_12148 : f4_12086_12148.accept 4 ⟨⟨92160000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12086_12119 done_f4_12124_12148 (by decide +kernel)
theorem done_f4_12059_12148 : f4_12059_12148.accept 4 ⟨⟨81920000000,102400000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_12059 done_f4_12086_12148 (by decide +kernel)
theorem done_p4_12154 : p4_12154.accept 4 ⟨⟨102400000000,112640000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12167 : p4_12167.accept 4 ⟨⟨102400000000,112640000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12154_12178 : f4_12154_12178.accept 4 ⟨⟨102400000000,112640000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12154 done_p4_12167 (by decide +kernel)
theorem done_p4_12181 : p4_12181.accept 4 ⟨⟨112640000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12154_12197 : f4_12154_12197.accept 4 ⟨⟨102400000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12154_12178 done_p4_12181 (by decide +kernel)
theorem done_f4_12059_12197 : f4_12059_12197.accept 4 ⟨⟨81920000000,122880000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12059_12148 done_f4_12154_12197 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
