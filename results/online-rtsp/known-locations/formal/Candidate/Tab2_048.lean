import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_5269 : p2_5269.accept 2 ⟨⟨92160000000,97280000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5281 : p2_5281.accept 2 ⟨⟨92160000000,97280000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5269_5302 : f2_5269_5302.accept 2 ⟨⟨92160000000,97280000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5269 done_p2_5281 (by decide +kernel)
theorem done_p2_5306 : p2_5306.accept 2 ⟨⟨97280000000,102400000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5320 : p2_5320.accept 2 ⟨⟨97280000000,99840000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5334 : p2_5334.accept 2 ⟨⟨99840000000,102400000000⟩,⟨46080000000,48640000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5344 : p2_5344.accept 2 ⟨⟨99840000000,102400000000⟩,⟨48640000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5334_5361 : f2_5334_5361.accept 2 ⟨⟨99840000000,102400000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5334 done_p2_5344 (by decide +kernel)
theorem done_f2_5320_5361 : f2_5320_5361.accept 2 ⟨⟨97280000000,102400000000⟩,⟨46080000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5320 done_f2_5334_5361 (by decide +kernel)
theorem done_f2_5306_5361 : f2_5306_5361.accept 2 ⟨⟨97280000000,102400000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5306 done_f2_5320_5361 (by decide +kernel)
theorem done_f2_5269_5361 : f2_5269_5361.accept 2 ⟨⟨92160000000,102400000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5269_5302 done_f2_5306_5361 (by decide +kernel)
theorem done_p2_5369 : p2_5369.accept 2 ⟨⟨92160000000,94720000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5390 : p2_5390.accept 2 ⟨⟨94720000000,97280000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5369_5402 : f2_5369_5402.accept 2 ⟨⟨92160000000,97280000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5369 done_p2_5390 (by decide +kernel)
theorem done_p2_5403 : p2_5403.accept 2 ⟨⟨92160000000,97280000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5369_5403 : f2_5369_5403.accept 2 ⟨⟨92160000000,97280000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5369_5402 done_p2_5403 (by decide +kernel)
theorem done_p2_5410 : p2_5410.accept 2 ⟨⟨97280000000,98560000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5421 : p2_5421.accept 2 ⟨⟨98560000000,99840000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5410_5435 : f2_5410_5435.accept 2 ⟨⟨97280000000,99840000000⟩,⟨51200000000,53760000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_5410 done_p2_5421 (by decide +kernel)
theorem done_p2_5436 : p2_5436.accept 2 ⟨⟨97280000000,99840000000⟩,⟨53760000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5410_5436 : f2_5410_5436.accept 2 ⟨⟨97280000000,99840000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5410_5435 done_p2_5436 (by decide +kernel)
theorem done_p2_5437 : p2_5437.accept 2 ⟨⟨99840000000,102400000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5410_5437 : f2_5410_5437.accept 2 ⟨⟨97280000000,102400000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5410_5436 done_p2_5437 (by decide +kernel)
theorem done_p2_5438 : p2_5438.accept 2 ⟨⟨97280000000,102400000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5410_5438 : f2_5410_5438.accept 2 ⟨⟨97280000000,102400000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5410_5437 done_p2_5438 (by decide +kernel)
theorem done_f2_5369_5438 : f2_5369_5438.accept 2 ⟨⟨92160000000,102400000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5369_5403 done_f2_5410_5438 (by decide +kernel)
theorem done_f2_5269_5438 : f2_5269_5438.accept 2 ⟨⟨92160000000,102400000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5269_5361 done_f2_5369_5438 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
