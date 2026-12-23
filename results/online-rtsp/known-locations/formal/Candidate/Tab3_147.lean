import Candidate.Sheet3_10
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_18658 : p3_18658.accept 3 ⟨⟨133120000000,135680000000⟩,⟨153600000000,156160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18673 : p3_18673.accept 3 ⟨⟨133120000000,135680000000⟩,⟨156160000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18658_18684 : f3_18658_18684.accept 3 ⟨⟨133120000000,135680000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18658 done_p3_18673 (by decide +kernel)
theorem done_p3_18689 : p3_18689.accept 3 ⟨⟨135680000000,138240000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18658_18707 : f3_18658_18707.accept 3 ⟨⟨133120000000,138240000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18658_18684 done_p3_18689 (by decide +kernel)
theorem done_p3_18713 : p3_18713.accept 3 ⟨⟨133120000000,135680000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18728 : p3_18728.accept 3 ⟨⟨133120000000,135680000000⟩,⟨161280000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18713_18739 : f3_18713_18739.accept 3 ⟨⟨133120000000,135680000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18713 done_p3_18728 (by decide +kernel)
theorem done_p3_18744 : p3_18744.accept 3 ⟨⟨135680000000,138240000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18713_18752 : f3_18713_18752.accept 3 ⟨⟨133120000000,138240000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18713_18739 done_p3_18744 (by decide +kernel)
theorem done_f3_18658_18752 : f3_18658_18752.accept 3 ⟨⟨133120000000,138240000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_18658_18707 done_f3_18713_18752 (by decide +kernel)
theorem done_p3_18757 : p3_18757.accept 3 ⟨⟨138240000000,143360000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_18768 : p3_18768.accept 3 ⟨⟨138240000000,143360000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_18757_18781 : f3_18757_18781.accept 3 ⟨⟨138240000000,143360000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_18757 done_p3_18768 (by decide +kernel)
theorem done_f3_18658_18781 : f3_18658_18781.accept 3 ⟨⟨133120000000,143360000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_18658_18752 done_f3_18757_18781 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
