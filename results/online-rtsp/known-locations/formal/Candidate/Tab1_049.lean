import Candidate.Sheet1_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_5826 : p1_5826.accept 1 ⟨⟨20480000000,30720000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5848 : p1_5848.accept 1 ⟨⟨20480000000,30720000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5826_5860 : f1_5826_5860.accept 1 ⟨⟨20480000000,30720000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5826 done_p1_5848 (by decide +kernel)
theorem done_p1_5863 : p1_5863.accept 1 ⟨⟨30720000000,40960000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5878 : p1_5878.accept 1 ⟨⟨30720000000,40960000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5863_5889 : f1_5863_5889.accept 1 ⟨⟨30720000000,40960000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5863 done_p1_5878 (by decide +kernel)
theorem done_f1_5826_5889 : f1_5826_5889.accept 1 ⟨⟨20480000000,40960000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5826_5860 done_f1_5863_5889 (by decide +kernel)
theorem done_p1_5895 : p1_5895.accept 1 ⟨⟨20480000000,30720000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_5912 : p1_5912.accept 1 ⟨⟨20480000000,30720000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5895_5931 : f1_5895_5931.accept 1 ⟨⟨20480000000,30720000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_5895 done_p1_5912 (by decide +kernel)
theorem done_p1_5934 : p1_5934.accept 1 ⟨⟨30720000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_5895_5938 : f1_5895_5938.accept 1 ⟨⟨20480000000,40960000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_5895_5931 done_p1_5934 (by decide +kernel)
theorem done_f1_5826_5938 : f1_5826_5938.accept 1 ⟨⟨20480000000,40960000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_5826_5889 done_f1_5895_5938 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
