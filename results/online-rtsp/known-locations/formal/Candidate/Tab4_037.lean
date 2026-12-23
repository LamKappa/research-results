import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4735 : p4_4735.accept 4 ⟨⟨66560000000,67840000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4758 : p4_4758.accept 4 ⟨⟨67840000000,69120000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4735_4764 : f4_4735_4764.accept 4 ⟨⟨66560000000,69120000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4735 done_p4_4758 (by decide +kernel)
theorem done_p4_4770 : p4_4770.accept 4 ⟨⟨66560000000,67840000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4787 : p4_4787.accept 4 ⟨⟨67840000000,69120000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4770_4807 : f4_4770_4807.accept 4 ⟨⟨66560000000,69120000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4770 done_p4_4787 (by decide +kernel)
theorem done_f4_4735_4807 : f4_4735_4807.accept 4 ⟨⟨66560000000,69120000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4735_4764 done_f4_4770_4807 (by decide +kernel)
theorem done_p4_4812 : p4_4812.accept 4 ⟨⟨69120000000,71680000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4825 : p4_4825.accept 4 ⟨⟨69120000000,71680000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4812_4846 : f4_4812_4846.accept 4 ⟨⟨69120000000,71680000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4812 done_p4_4825 (by decide +kernel)
theorem done_f4_4735_4846 : f4_4735_4846.accept 4 ⟨⟨66560000000,71680000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4735_4807 done_f4_4812_4846 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
