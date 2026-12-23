import Candidate.Sheet5_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_9581 : p5_9581.accept 5 ⟨⟨30720000000,35840000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9596 : p5_9596.accept 5 ⟨⟨30720000000,35840000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9581_9607 : f5_9581_9607.accept 5 ⟨⟨30720000000,35840000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9581 done_p5_9596 (by decide +kernel)
theorem done_p5_9612 : p5_9612.accept 5 ⟨⟨35840000000,40960000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9627 : p5_9627.accept 5 ⟨⟨35840000000,40960000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9612_9638 : f5_9612_9638.accept 5 ⟨⟨35840000000,40960000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9612 done_p5_9627 (by decide +kernel)
theorem done_f5_9581_9638 : f5_9581_9638.accept 5 ⟨⟨30720000000,40960000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9581_9607 done_f5_9612_9638 (by decide +kernel)
theorem done_p5_9644 : p5_9644.accept 5 ⟨⟨30720000000,35840000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9659 : p5_9659.accept 5 ⟨⟨30720000000,35840000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9644_9670 : f5_9644_9670.accept 5 ⟨⟨30720000000,35840000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9644 done_p5_9659 (by decide +kernel)
theorem done_p5_9675 : p5_9675.accept 5 ⟨⟨35840000000,40960000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_9690 : p5_9690.accept 5 ⟨⟨35840000000,40960000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_9675_9701 : f5_9675_9701.accept 5 ⟨⟨35840000000,40960000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_9675 done_p5_9690 (by decide +kernel)
theorem done_f5_9644_9701 : f5_9644_9701.accept 5 ⟨⟨30720000000,40960000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_9644_9670 done_f5_9675_9701 (by decide +kernel)
theorem done_f5_9581_9701 : f5_9581_9701.accept 5 ⟨⟨30720000000,40960000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_9581_9638 done_f5_9644_9701 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
