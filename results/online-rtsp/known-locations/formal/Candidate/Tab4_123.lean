import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_15808 : p4_15808.accept 4 ⟨⟨143360000000,153600000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15835 : p4_15835.accept 4 ⟨⟨153600000000,163840000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15850 : p4_15850.accept 4 ⟨⟨153600000000,163840000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15835_15865 : f4_15835_15865.accept 4 ⟨⟨153600000000,163840000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15835 done_p4_15850 (by decide +kernel)
theorem done_f4_15808_15865 : f4_15808_15865.accept 4 ⟨⟨143360000000,163840000000⟩,⟨122880000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15808 done_f4_15835_15865 (by decide +kernel)
theorem done_p4_15871 : p4_15871.accept 4 ⟨⟨143360000000,153600000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15887 : p4_15887.accept 4 ⟨⟨143360000000,148480000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15903 : p4_15903.accept 4 ⟨⟨148480000000,153600000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15887_15913 : f4_15887_15913.accept 4 ⟨⟨143360000000,153600000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15887 done_p4_15903 (by decide +kernel)
theorem done_f4_15871_15913 : f4_15871_15913.accept 4 ⟨⟨143360000000,153600000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15871 done_f4_15887_15913 (by decide +kernel)
theorem done_p4_15918 : p4_15918.accept 4 ⟨⟨153600000000,163840000000⟩,⟨143360000000,153600000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15935 : p4_15935.accept 4 ⟨⟨153600000000,158720000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15957 : p4_15957.accept 4 ⟨⟨158720000000,163840000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15935_15964 : f4_15935_15964.accept 4 ⟨⟨153600000000,163840000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15935 done_p4_15957 (by decide +kernel)
theorem done_f4_15918_15964 : f4_15918_15964.accept 4 ⟨⟨153600000000,163840000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_15918 done_f4_15935_15964 (by decide +kernel)
theorem done_f4_15871_15964 : f4_15871_15964.accept 4 ⟨⟨143360000000,163840000000⟩,⟨143360000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_15871_15913 done_f4_15918_15964 (by decide +kernel)
theorem done_f4_15808_15964 : f4_15808_15964.accept 4 ⟨⟨143360000000,163840000000⟩,⟨122880000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_15808_15865 done_f4_15871_15964 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
