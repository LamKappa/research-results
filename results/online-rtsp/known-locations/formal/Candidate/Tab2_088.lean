import Candidate.Sheet2_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_10041 : p2_10041.accept 2 ⟨⟨122880000000,133120000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_10064 : p2_10064.accept 2 ⟨⟨122880000000,128000000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_10083 : p2_10083.accept 2 ⟨⟨128000000000,133120000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_10064_10097 : f2_10064_10097.accept 2 ⟨⟨122880000000,133120000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_10064 done_p2_10083 (by decide +kernel)
theorem done_f2_10041_10097 : f2_10041_10097.accept 2 ⟨⟨122880000000,133120000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_10041 done_f2_10064_10097 (by decide +kernel)
theorem done_p2_10101 : p2_10101.accept 2 ⟨⟨133120000000,143360000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_10041_10114 : f2_10041_10114.accept 2 ⟨⟨122880000000,143360000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_10041_10097 done_p2_10101 (by decide +kernel)
theorem done_p2_10119 : p2_10119.accept 2 ⟨⟨122880000000,133120000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_10140 : p2_10140.accept 2 ⟨⟨122880000000,133120000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_10119_10152 : f2_10119_10152.accept 2 ⟨⟨122880000000,133120000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_10119 done_p2_10140 (by decide +kernel)
theorem done_p2_10157 : p2_10157.accept 2 ⟨⟨133120000000,143360000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_10119_10165 : f2_10119_10165.accept 2 ⟨⟨122880000000,143360000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_10119_10152 done_p2_10157 (by decide +kernel)
theorem done_f2_10041_10165 : f2_10041_10165.accept 2 ⟨⟨122880000000,143360000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_10041_10114 done_f2_10119_10165 (by decide +kernel)
theorem done_p2_10170 : p2_10170.accept 2 ⟨⟨143360000000,163840000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_10041_10184 : f2_10041_10184.accept 2 ⟨⟨122880000000,163840000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_10041_10165 done_p2_10170 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
