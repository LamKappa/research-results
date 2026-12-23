import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4226 : p4_4226.accept 4 ⟨⟨61440000000,62720000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4250 : p4_4250.accept 4 ⟨⟨62720000000,64000000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4226_4258 : f4_4226_4258.accept 4 ⟨⟨61440000000,64000000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4226 done_p4_4250 (by decide +kernel)
theorem done_p4_4264 : p4_4264.accept 4 ⟨⟨61440000000,62720000000⟩,⟨104960000000,106240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4278 : p4_4278.accept 4 ⟨⟨61440000000,62720000000⟩,⟨106240000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4264_4288 : f4_4264_4288.accept 4 ⟨⟨61440000000,62720000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4264 done_p4_4278 (by decide +kernel)
theorem done_p4_4293 : p4_4293.accept 4 ⟨⟨62720000000,64000000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4264_4315 : f4_4264_4315.accept 4 ⟨⟨61440000000,64000000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4264_4288 done_p4_4293 (by decide +kernel)
theorem done_f4_4226_4315 : f4_4226_4315.accept 4 ⟨⟨61440000000,64000000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4226_4258 done_f4_4264_4315 (by decide +kernel)
theorem done_p4_4320 : p4_4320.accept 4 ⟨⟨64000000000,66560000000⟩,⟨102400000000,104960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4334 : p4_4334.accept 4 ⟨⟨64000000000,66560000000⟩,⟨104960000000,107520000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4320_4352 : f4_4320_4352.accept 4 ⟨⟨64000000000,66560000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4320 done_p4_4334 (by decide +kernel)
theorem done_f4_4226_4352 : f4_4226_4352.accept 4 ⟨⟨61440000000,66560000000⟩,⟨102400000000,107520000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4226_4315 done_f4_4320_4352 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
