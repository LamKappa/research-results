import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_14004 : p5_14004.accept 5 ⟨⟨51200000000,53760000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14019 : p5_14019.accept 5 ⟨⟨53760000000,56320000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14004_14040 : f5_14004_14040.accept 5 ⟨⟨51200000000,56320000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_14004 done_p5_14019 (by decide +kernel)
theorem done_p5_14045 : p5_14045.accept 5 ⟨⟨51200000000,53760000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14061 : p5_14061.accept 5 ⟨⟨53760000000,56320000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14045_14079 : f5_14045_14079.accept 5 ⟨⟨51200000000,56320000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_14045 done_p5_14061 (by decide +kernel)
theorem done_f5_14004_14079 : f5_14004_14079.accept 5 ⟨⟨51200000000,56320000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14004_14040 done_f5_14045_14079 (by decide +kernel)
theorem done_p5_14086 : p5_14086.accept 5 ⟨⟨56320000000,58880000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14101 : p5_14101.accept 5 ⟨⟨56320000000,58880000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14086_14112 : f5_14086_14112.accept 5 ⟨⟨56320000000,58880000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14086 done_p5_14101 (by decide +kernel)
theorem done_p5_14117 : p5_14117.accept 5 ⟨⟨58880000000,61440000000⟩,⟨92160000000,94720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14132 : p5_14132.accept 5 ⟨⟨58880000000,61440000000⟩,⟨94720000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14117_14143 : f5_14117_14143.accept 5 ⟨⟨58880000000,61440000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_14117 done_p5_14132 (by decide +kernel)
theorem done_f5_14086_14143 : f5_14086_14143.accept 5 ⟨⟨56320000000,61440000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14086_14112 done_f5_14117_14143 (by decide +kernel)
theorem done_p5_14149 : p5_14149.accept 5 ⟨⟨56320000000,58880000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_14172 : p5_14172.accept 5 ⟨⟨58880000000,61440000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_14149_14186 : f5_14149_14186.accept 5 ⟨⟨56320000000,61440000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p5_14149 done_p5_14172 (by decide +kernel)
theorem done_f5_14086_14186 : f5_14086_14186.accept 5 ⟨⟨56320000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_14086_14143 done_f5_14149_14186 (by decide +kernel)
theorem done_f5_14004_14186 : f5_14004_14186.accept 5 ⟨⟨51200000000,61440000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_14004_14079 done_f5_14086_14186 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
