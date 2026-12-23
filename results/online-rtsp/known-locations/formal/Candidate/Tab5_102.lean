import Candidate.Sheet5_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_12938 : p5_12938.accept 5 ⟨⟨61440000000,64000000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12953 : p5_12953.accept 5 ⟨⟨61440000000,64000000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12938_12964 : f5_12938_12964.accept 5 ⟨⟨61440000000,64000000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12938 done_p5_12953 (by decide +kernel)
theorem done_p5_12969 : p5_12969.accept 5 ⟨⟨64000000000,66560000000⟩,⟨71680000000,74240000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_12984 : p5_12984.accept 5 ⟨⟨64000000000,66560000000⟩,⟨74240000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_12969_12995 : f5_12969_12995.accept 5 ⟨⟨64000000000,66560000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_12969 done_p5_12984 (by decide +kernel)
theorem done_f5_12938_12995 : f5_12938_12995.accept 5 ⟨⟨61440000000,66560000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_12938_12964 done_f5_12969_12995 (by decide +kernel)
theorem done_p5_13001 : p5_13001.accept 5 ⟨⟨61440000000,64000000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13016 : p5_13016.accept 5 ⟨⟨61440000000,64000000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13001_13027 : f5_13001_13027.accept 5 ⟨⟨61440000000,64000000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13001 done_p5_13016 (by decide +kernel)
theorem done_p5_13032 : p5_13032.accept 5 ⟨⟨64000000000,66560000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_13047 : p5_13047.accept 5 ⟨⟨64000000000,66560000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_13032_13058 : f5_13032_13058.accept 5 ⟨⟨64000000000,66560000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_13032 done_p5_13047 (by decide +kernel)
theorem done_f5_13001_13058 : f5_13001_13058.accept 5 ⟨⟨61440000000,66560000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_13001_13027 done_f5_13032_13058 (by decide +kernel)
theorem done_f5_12938_13058 : f5_12938_13058.accept 5 ⟨⟨61440000000,66560000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_12938_12995 done_f5_13001_13058 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
