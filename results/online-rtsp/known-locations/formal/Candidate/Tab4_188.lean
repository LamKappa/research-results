import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_24471 : p4_24471.accept 4 ⟨⟨81920000000,87040000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24483 : p4_24483.accept 4 ⟨⟨87040000000,92160000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24471_24495 : f4_24471_24495.accept 4 ⟨⟨81920000000,92160000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24471 done_p4_24483 (by decide +kernel)
theorem done_p4_24500 : p4_24500.accept 4 ⟨⟨81920000000,92160000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24471_24518 : f4_24471_24518.accept 4 ⟨⟨81920000000,92160000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24471_24495 done_p4_24500 (by decide +kernel)
theorem done_p4_24523 : p4_24523.accept 4 ⟨⟨92160000000,97280000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24535 : p4_24535.accept 4 ⟨⟨97280000000,102400000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24523_24556 : f4_24523_24556.accept 4 ⟨⟨92160000000,102400000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24523 done_p4_24535 (by decide +kernel)
theorem done_p4_24560 : p4_24560.accept 4 ⟨⟨92160000000,102400000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24523_24583 : f4_24523_24583.accept 4 ⟨⟨92160000000,102400000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24523_24556 done_p4_24560 (by decide +kernel)
theorem done_f4_24471_24583 : f4_24471_24583.accept 4 ⟨⟨81920000000,102400000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_24471_24518 done_f4_24523_24583 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
