import Candidate.Sheet2_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_8960 : p2_8960.accept 2 ⟨⟨81920000000,87040000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8966 : p2_8966.accept 2 ⟨⟨87040000000,92160000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_8980 : p2_8980.accept 2 ⟨⟨87040000000,92160000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8966_8991 : f2_8966_8991.accept 2 ⟨⟨87040000000,92160000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_8966 done_p2_8980 (by decide +kernel)
theorem done_f2_8960_8991 : f2_8960_8991.accept 2 ⟨⟨81920000000,92160000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_8960 done_f2_8966_8991 (by decide +kernel)
theorem done_p2_8994 : p2_8994.accept 2 ⟨⟨81920000000,92160000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_8960_9012 : f2_8960_9012.accept 2 ⟨⟨81920000000,92160000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_8960_8991 done_p2_8994 (by decide +kernel)
theorem done_p2_9017 : p2_9017.accept 2 ⟨⟨92160000000,102400000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9040 : p2_9040.accept 2 ⟨⟨92160000000,97280000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_9053 : p2_9053.accept 2 ⟨⟨92160000000,97280000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9040_9064 : f2_9040_9064.accept 2 ⟨⟨92160000000,97280000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9040 done_p2_9053 (by decide +kernel)
theorem done_p2_9067 : p2_9067.accept 2 ⟨⟨97280000000,102400000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_9040_9071 : f2_9040_9071.accept 2 ⟨⟨92160000000,102400000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_9040_9064 done_p2_9067 (by decide +kernel)
theorem done_f2_9017_9071 : f2_9017_9071.accept 2 ⟨⟨92160000000,102400000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_9017 done_f2_9040_9071 (by decide +kernel)
theorem done_f2_8960_9071 : f2_8960_9071.accept 2 ⟨⟨81920000000,102400000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_8960_9012 done_f2_9017_9071 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
