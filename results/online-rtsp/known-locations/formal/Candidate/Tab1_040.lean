import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_4694 : p1_4694.accept 1 ⟨⟨30720000000,35840000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4709 : p1_4709.accept 1 ⟨⟨30720000000,35840000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4694_4720 : f1_4694_4720.accept 1 ⟨⟨30720000000,35840000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4694 done_p1_4709 (by decide +kernel)
theorem done_p1_4725 : p1_4725.accept 1 ⟨⟨35840000000,40960000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4740 : p1_4740.accept 1 ⟨⟨35840000000,40960000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4725_4751 : f1_4725_4751.accept 1 ⟨⟨35840000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4725 done_p1_4740 (by decide +kernel)
theorem done_f1_4694_4751 : f1_4694_4751.accept 1 ⟨⟨30720000000,40960000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4694_4720 done_f1_4725_4751 (by decide +kernel)
theorem done_p1_4757 : p1_4757.accept 1 ⟨⟨30720000000,35840000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4772 : p1_4772.accept 1 ⟨⟨30720000000,35840000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4757_4783 : f1_4757_4783.accept 1 ⟨⟨30720000000,35840000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4757 done_p1_4772 (by decide +kernel)
theorem done_p1_4788 : p1_4788.accept 1 ⟨⟨35840000000,40960000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_4803 : p1_4803.accept 1 ⟨⟨35840000000,40960000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_4788_4814 : f1_4788_4814.accept 1 ⟨⟨35840000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_4788 done_p1_4803 (by decide +kernel)
theorem done_f1_4757_4814 : f1_4757_4814.accept 1 ⟨⟨30720000000,40960000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_4757_4783 done_f1_4788_4814 (by decide +kernel)
theorem done_f1_4694_4814 : f1_4694_4814.accept 1 ⟨⟨30720000000,40960000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_4694_4751 done_f1_4757_4814 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
