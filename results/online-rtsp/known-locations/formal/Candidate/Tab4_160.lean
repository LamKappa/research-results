import Candidate.Sheet4_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_20975 : p4_20975.accept 4 ⟨⟨112640000000,115200000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_20987 : p4_20987.accept 4 ⟨⟨115200000000,117760000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20975_20999 : f4_20975_20999.accept 4 ⟨⟨112640000000,117760000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_20975 done_p4_20987 (by decide +kernel)
theorem done_p4_21003 : p4_21003.accept 4 ⟨⟨112640000000,117760000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_20975_21016 : f4_20975_21016.accept 4 ⟨⟨112640000000,117760000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_20975_20999 done_p4_21003 (by decide +kernel)
theorem done_p4_21021 : p4_21021.accept 4 ⟨⟨117760000000,122880000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_21036 : p4_21036.accept 4 ⟨⟨117760000000,122880000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_21021_21047 : f4_21021_21047.accept 4 ⟨⟨117760000000,122880000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_21021 done_p4_21036 (by decide +kernel)
theorem done_f4_20975_21047 : f4_20975_21047.accept 4 ⟨⟨112640000000,122880000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_20975_21016 done_f4_21021_21047 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
