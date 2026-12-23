import Candidate.Sheet5_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_514 : p5_514.accept 5 ⟨⟨5120000000,10240000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_529 : p5_529.accept 5 ⟨⟨5120000000,10240000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_514_540 : f5_514_540.accept 5 ⟨⟨5120000000,10240000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_514 done_p5_529 (by decide +kernel)
theorem done_p5_545 : p5_545.accept 5 ⟨⟨5120000000,10240000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_560 : p5_560.accept 5 ⟨⟨5120000000,10240000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_545_571 : f5_545_571.accept 5 ⟨⟨5120000000,10240000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_545 done_p5_560 (by decide +kernel)
theorem done_f5_514_571 : f5_514_571.accept 5 ⟨⟨5120000000,10240000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_514_540 done_f5_545_571 (by decide +kernel)
theorem done_p5_577 : p5_577.accept 5 ⟨⟨5120000000,10240000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_592 : p5_592.accept 5 ⟨⟨5120000000,10240000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_577_603 : f5_577_603.accept 5 ⟨⟨5120000000,10240000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_577 done_p5_592 (by decide +kernel)
theorem done_p5_608 : p5_608.accept 5 ⟨⟨5120000000,10240000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_623 : p5_623.accept 5 ⟨⟨5120000000,10240000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_608_634 : f5_608_634.accept 5 ⟨⟨5120000000,10240000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_608 done_p5_623 (by decide +kernel)
theorem done_f5_577_634 : f5_577_634.accept 5 ⟨⟨5120000000,10240000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_577_603 done_f5_608_634 (by decide +kernel)
theorem done_f5_514_634 : f5_514_634.accept 5 ⟨⟨5120000000,10240000000⟩,⟨204800000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_514_571 done_f5_577_634 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
