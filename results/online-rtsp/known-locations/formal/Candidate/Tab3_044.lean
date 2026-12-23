import Candidate.Sheet3_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_5631 : p3_5631.accept 3 ⟨⟨30720000000,35840000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5646 : p3_5646.accept 3 ⟨⟨30720000000,35840000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5631_5657 : f3_5631_5657.accept 3 ⟨⟨30720000000,35840000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5631 done_p3_5646 (by decide +kernel)
theorem done_p3_5662 : p3_5662.accept 3 ⟨⟨35840000000,40960000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5631_5684 : f3_5631_5684.accept 3 ⟨⟨30720000000,40960000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5631_5657 done_p3_5662 (by decide +kernel)
theorem done_p3_5690 : p3_5690.accept 3 ⟨⟨30720000000,35840000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5703 : p3_5703.accept 3 ⟨⟨30720000000,35840000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5690_5714 : f3_5690_5714.accept 3 ⟨⟨30720000000,35840000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5690 done_p3_5703 (by decide +kernel)
theorem done_p3_5719 : p3_5719.accept 3 ⟨⟨35840000000,40960000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_5734 : p3_5734.accept 3 ⟨⟨35840000000,40960000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_5719_5743 : f3_5719_5743.accept 3 ⟨⟨35840000000,40960000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_5719 done_p3_5734 (by decide +kernel)
theorem done_f3_5690_5743 : f3_5690_5743.accept 3 ⟨⟨30720000000,40960000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_5690_5714 done_f3_5719_5743 (by decide +kernel)
theorem done_f3_5631_5743 : f3_5631_5743.accept 3 ⟨⟨30720000000,40960000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_5631_5684 done_f3_5690_5743 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
