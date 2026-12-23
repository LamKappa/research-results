import Candidate.Sheet3_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_12003 : p3_12003.accept 3 ⟨⟨61440000000,64000000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12020 : p3_12020.accept 3 ⟨⟨64000000000,66560000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12003_12031 : f3_12003_12031.accept 3 ⟨⟨61440000000,66560000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12003 done_p3_12020 (by decide +kernel)
theorem done_p3_12036 : p3_12036.accept 3 ⟨⟨61440000000,64000000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12059 : p3_12059.accept 3 ⟨⟨64000000000,66560000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12036_12072 : f3_12036_12072.accept 3 ⟨⟨61440000000,66560000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12036 done_p3_12059 (by decide +kernel)
theorem done_f3_12003_12072 : f3_12003_12072.accept 3 ⟨⟨61440000000,66560000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12003_12031 done_f3_12036_12072 (by decide +kernel)
theorem done_p3_12079 : p3_12079.accept 3 ⟨⟨66560000000,69120000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12096 : p3_12096.accept 3 ⟨⟨69120000000,71680000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12079_12112 : f3_12079_12112.accept 3 ⟨⟨66560000000,71680000000⟩,⟨133120000000,138240000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12079 done_p3_12096 (by decide +kernel)
theorem done_p3_12117 : p3_12117.accept 3 ⟨⟨66560000000,69120000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12130 : p3_12130.accept 3 ⟨⟨69120000000,71680000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12117_12141 : f3_12117_12141.accept 3 ⟨⟨66560000000,71680000000⟩,⟨138240000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_12117 done_p3_12130 (by decide +kernel)
theorem done_f3_12079_12141 : f3_12079_12141.accept 3 ⟨⟨66560000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12079_12112 done_f3_12117_12141 (by decide +kernel)
theorem done_f3_12003_12141 : f3_12003_12141.accept 3 ⟨⟨61440000000,71680000000⟩,⟨133120000000,143360000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12003_12072 done_f3_12079_12141 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
