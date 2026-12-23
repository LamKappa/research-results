import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_12892 : p1_12892.accept 1 ⟨⟨92160000000,93440000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12904 : p1_12904.accept 1 ⟨⟨93440000000,94720000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12892_12917 : f1_12892_12917.accept 1 ⟨⟨92160000000,94720000000⟩,⟨112640000000,115200000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_12892 done_p1_12904 (by decide +kernel)
theorem done_p1_12921 : p1_12921.accept 1 ⟨⟨92160000000,94720000000⟩,⟨115200000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12892_12930 : f1_12892_12930.accept 1 ⟨⟨92160000000,94720000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12892_12917 done_p1_12921 (by decide +kernel)
theorem done_p1_12935 : p1_12935.accept 1 ⟨⟨94720000000,97280000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12892_12945 : f1_12892_12945.accept 1 ⟨⟨92160000000,97280000000⟩,⟨112640000000,117760000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12892_12930 done_p1_12935 (by decide +kernel)
theorem done_p1_12950 : p1_12950.accept 1 ⟨⟨92160000000,97280000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12892_12968 : f1_12892_12968.accept 1 ⟨⟨92160000000,97280000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_12892_12945 done_p1_12950 (by decide +kernel)
theorem done_p1_12974 : p1_12974.accept 1 ⟨⟨97280000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12892_12993 : f1_12892_12993.accept 1 ⟨⟨92160000000,102400000000⟩,⟨112640000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12892_12968 done_p1_12974 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
