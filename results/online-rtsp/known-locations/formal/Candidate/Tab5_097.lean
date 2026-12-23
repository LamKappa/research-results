import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_12203 : p5_12203.accept 5 ⟨⟨51200000000,53760000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12218 : p5_12218.accept 5 ⟨⟨53760000000,56320000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12203_12229 : f5_12203_12229.accept 5 ⟨⟨51200000000,56320000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_12203 done_p5_12218 (by decide +kernel)
theorem done_p5_12233 : p5_12233.accept 5 ⟨⟨51200000000,56320000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12203_12256 : f5_12203_12256.accept 5 ⟨⟨51200000000,56320000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_12203_12229 done_p5_12233 (by decide +kernel)
theorem done_p5_12262 : p5_12262.accept 5 ⟨⟨56320000000,58880000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12280 : p5_12280.accept 5 ⟨⟨58880000000,61440000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12295 : p5_12295.accept 5 ⟨⟨58880000000,61440000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12280_12306 : f5_12280_12306.accept 5 ⟨⟨58880000000,61440000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12280 done_p5_12295 (by decide +kernel)
theorem done_f5_12262_12306 : f5_12262_12306.accept 5 ⟨⟨56320000000,61440000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_12262 done_f5_12280_12306 (by decide +kernel)
theorem done_p5_12311 : p5_12311.accept 5 ⟨⟨56320000000,58880000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12335 : p5_12335.accept 5 ⟨⟨58880000000,61440000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12350 : p5_12350.accept 5 ⟨⟨58880000000,61440000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12335_12361 : f5_12335_12361.accept 5 ⟨⟨58880000000,61440000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12335 done_p5_12350 (by decide +kernel)
theorem done_f5_12311_12361 : f5_12311_12361.accept 5 ⟨⟨56320000000,61440000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_12311 done_f5_12335_12361 (by decide +kernel)
theorem done_f5_12262_12361 : f5_12262_12361.accept 5 ⟨⟨56320000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_12262_12306 done_f5_12311_12361 (by decide +kernel)
theorem done_f5_12203_12361 : f5_12203_12361.accept 5 ⟨⟨51200000000,61440000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12203_12256 done_f5_12262_12361 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
