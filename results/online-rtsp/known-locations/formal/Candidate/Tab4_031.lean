import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4018 : p4_4018.accept 4 ⟨⟨61440000000,66560000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4032 : p4_4032.accept 4 ⟨⟨61440000000,66560000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4018_4042 : f4_4018_4042.accept 4 ⟨⟨61440000000,66560000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4018 done_p4_4032 (by decide +kernel)
theorem done_p4_4046 : p4_4046.accept 4 ⟨⟨66560000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4018_4059 : f4_4018_4059.accept 4 ⟨⟨61440000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4018_4042 done_p4_4046 (by decide +kernel)
theorem done_p4_4066 : p4_4066.accept 4 ⟨⟨61440000000,66560000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4091 : p4_4091.accept 4 ⟨⟨61440000000,64000000000⟩,⟨97280000000,99840000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4107 : p4_4107.accept 4 ⟨⟨61440000000,64000000000⟩,⟨99840000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4091_4120 : f4_4091_4120.accept 4 ⟨⟨61440000000,64000000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4091 done_p4_4107 (by decide +kernel)
theorem done_p4_4125 : p4_4125.accept 4 ⟨⟨64000000000,66560000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4091_4145 : f4_4091_4145.accept 4 ⟨⟨61440000000,66560000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4091_4120 done_p4_4125 (by decide +kernel)
theorem done_f4_4066_4145 : f4_4066_4145.accept 4 ⟨⟨61440000000,66560000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4066 done_f4_4091_4145 (by decide +kernel)
theorem done_p4_4150 : p4_4150.accept 4 ⟨⟨66560000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4066_4168 : f4_4066_4168.accept 4 ⟨⟨61440000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4066_4145 done_p4_4150 (by decide +kernel)
theorem done_f4_4018_4168 : f4_4018_4168.accept 4 ⟨⟨61440000000,71680000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4018_4059 done_f4_4066_4168 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
