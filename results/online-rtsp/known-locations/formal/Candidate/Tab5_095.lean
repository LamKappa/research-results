import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_11948 : p5_11948.accept 5 ⟨⟨46080000000,48640000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11963 : p5_11963.accept 5 ⟨⟨46080000000,48640000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11948_11974 : f5_11948_11974.accept 5 ⟨⟨46080000000,48640000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11948 done_p5_11963 (by decide +kernel)
theorem done_p5_11979 : p5_11979.accept 5 ⟨⟨48640000000,51200000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11948_11995 : f5_11948_11995.accept 5 ⟨⟨46080000000,51200000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11948_11974 done_p5_11979 (by decide +kernel)
theorem done_p5_12001 : p5_12001.accept 5 ⟨⟨46080000000,48640000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12016 : p5_12016.accept 5 ⟨⟨46080000000,48640000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12001_12025 : f5_12001_12025.accept 5 ⟨⟨46080000000,48640000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12001 done_p5_12016 (by decide +kernel)
theorem done_p5_12029 : p5_12029.accept 5 ⟨⟨48640000000,51200000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12001_12040 : f5_12001_12040.accept 5 ⟨⟨46080000000,51200000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12001_12025 done_p5_12029 (by decide +kernel)
theorem done_f5_11948_12040 : f5_11948_12040.accept 5 ⟨⟨46080000000,51200000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_11948_11995 done_f5_12001_12040 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
