import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_8067 : p3_8067.accept 3 ⟨⟨56320000000,61440000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8089 : p3_8089.accept 3 ⟨⟨56320000000,58880000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8107 : p3_8107.accept 3 ⟨⟨56320000000,58880000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8089_8120 : f3_8089_8120.accept 3 ⟨⟨56320000000,58880000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8089 done_p3_8107 (by decide +kernel)
theorem done_p3_8123 : p3_8123.accept 3 ⟨⟨58880000000,61440000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8089_8137 : f3_8089_8137.accept 3 ⟨⟨56320000000,61440000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8089_8120 done_p3_8123 (by decide +kernel)
theorem done_f3_8067_8137 : f3_8067_8137.accept 3 ⟨⟨56320000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8067 done_f3_8089_8137 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
