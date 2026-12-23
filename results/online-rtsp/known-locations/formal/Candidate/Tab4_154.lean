import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_20153 : p4_20153.accept 4 ⟨⟨102400000000,104960000000⟩,⟨204800000000,207360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20168 : p4_20168.accept 4 ⟨⟨102400000000,104960000000⟩,⟨207360000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20153_20181 : f4_20153_20181.accept 4 ⟨⟨102400000000,104960000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20153 done_p4_20168 (by decide +kernel)
theorem done_p4_20186 : p4_20186.accept 4 ⟨⟨104960000000,107520000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20153_20204 : f4_20153_20204.accept 4 ⟨⟨102400000000,107520000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20153_20181 done_p4_20186 (by decide +kernel)
theorem done_p4_20210 : p4_20210.accept 4 ⟨⟨102400000000,104960000000⟩,⟨209920000000,212480000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20224 : p4_20224.accept 4 ⟨⟨102400000000,104960000000⟩,⟨212480000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20210_20234 : f4_20210_20234.accept 4 ⟨⟨102400000000,104960000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20210 done_p4_20224 (by decide +kernel)
theorem done_p4_20237 : p4_20237.accept 4 ⟨⟨104960000000,107520000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20210_20247 : f4_20210_20247.accept 4 ⟨⟨102400000000,107520000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20210_20234 done_p4_20237 (by decide +kernel)
theorem done_f4_20153_20247 : f4_20153_20247.accept 4 ⟨⟨102400000000,107520000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20153_20204 done_f4_20210_20247 (by decide +kernel)
theorem done_p4_20253 : p4_20253.accept 4 ⟨⟨107520000000,112640000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20272 : p4_20272.accept 4 ⟨⟨107520000000,112640000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20253_20288 : f4_20253_20288.accept 4 ⟨⟨107520000000,112640000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_20253 done_p4_20272 (by decide +kernel)
theorem done_f4_20153_20288 : f4_20153_20288.accept 4 ⟨⟨102400000000,112640000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20153_20247 done_f4_20253_20288 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
