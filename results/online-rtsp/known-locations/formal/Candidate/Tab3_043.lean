import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_5504 : p3_5504.accept 3 ⟨⟨20480000000,25600000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5519 : p3_5519.accept 3 ⟨⟨20480000000,25600000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5504_5530 : f3_5504_5530.accept 3 ⟨⟨20480000000,25600000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5504 done_p3_5519 (by decide +kernel)
theorem done_p3_5535 : p3_5535.accept 3 ⟨⟨25600000000,30720000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5550 : p3_5550.accept 3 ⟨⟨25600000000,30720000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5535_5561 : f3_5535_5561.accept 3 ⟨⟨25600000000,30720000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5535 done_p3_5550 (by decide +kernel)
theorem done_f3_5504_5561 : f3_5504_5561.accept 3 ⟨⟨20480000000,30720000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5504_5530 done_f3_5535_5561 (by decide +kernel)
theorem done_p3_5567 : p3_5567.accept 3 ⟨⟨20480000000,25600000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5582 : p3_5582.accept 3 ⟨⟨20480000000,25600000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5567_5593 : f3_5567_5593.accept 3 ⟨⟨20480000000,25600000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5567 done_p3_5582 (by decide +kernel)
theorem done_p3_5598 : p3_5598.accept 3 ⟨⟨25600000000,30720000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5613 : p3_5613.accept 3 ⟨⟨25600000000,30720000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5598_5624 : f3_5598_5624.accept 3 ⟨⟨25600000000,30720000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5598 done_p3_5613 (by decide +kernel)
theorem done_f3_5567_5624 : f3_5567_5624.accept 3 ⟨⟨20480000000,30720000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5567_5593 done_f3_5598_5624 (by decide +kernel)
theorem done_f3_5504_5624 : f3_5504_5624.accept 3 ⟨⟨20480000000,30720000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5504_5561 done_f3_5567_5624 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
