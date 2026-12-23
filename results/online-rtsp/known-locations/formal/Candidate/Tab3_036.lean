import Candidate.Sheet3_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_4573 : p3_4573.accept 3 ⟨⟨30720000000,35840000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4588 : p3_4588.accept 3 ⟨⟨30720000000,35840000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4573_4599 : f3_4573_4599.accept 3 ⟨⟨30720000000,35840000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4573 done_p3_4588 (by decide +kernel)
theorem done_p3_4604 : p3_4604.accept 3 ⟨⟨35840000000,40960000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4623 : p3_4623.accept 3 ⟨⟨35840000000,40960000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4604_4634 : f3_4604_4634.accept 3 ⟨⟨35840000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4604 done_p3_4623 (by decide +kernel)
theorem done_f3_4573_4634 : f3_4573_4634.accept 3 ⟨⟨30720000000,40960000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4573_4599 done_f3_4604_4634 (by decide +kernel)
theorem done_p3_4640 : p3_4640.accept 3 ⟨⟨30720000000,35840000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4655 : p3_4655.accept 3 ⟨⟨30720000000,35840000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4640_4670 : f3_4640_4670.accept 3 ⟨⟨30720000000,35840000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4640 done_p3_4655 (by decide +kernel)
theorem done_p3_4676 : p3_4676.accept 3 ⟨⟨35840000000,40960000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_4694 : p3_4694.accept 3 ⟨⟨35840000000,40960000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_4676_4709 : f3_4676_4709.accept 3 ⟨⟨35840000000,40960000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_4676 done_p3_4694 (by decide +kernel)
theorem done_f3_4640_4709 : f3_4640_4709.accept 3 ⟨⟨30720000000,40960000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_4640_4670 done_f3_4676_4709 (by decide +kernel)
theorem done_f3_4573_4709 : f3_4573_4709.accept 3 ⟨⟨30720000000,40960000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_4573_4634 done_f3_4640_4709 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
