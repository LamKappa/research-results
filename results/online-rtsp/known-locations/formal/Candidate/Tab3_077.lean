import Candidate.Sheet3_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_10059 : p3_10059.accept 3 ⟨⟨61440000000,64000000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10077 : p3_10077.accept 3 ⟨⟨64000000000,66560000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10059_10083 : f3_10059_10083.accept 3 ⟨⟨61440000000,66560000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10059 done_p3_10077 (by decide +kernel)
theorem done_p3_10089 : p3_10089.accept 3 ⟨⟨61440000000,64000000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10110 : p3_10110.accept 3 ⟨⟨64000000000,66560000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10089_10114 : f3_10089_10114.accept 3 ⟨⟨61440000000,66560000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10089 done_p3_10110 (by decide +kernel)
theorem done_f3_10059_10114 : f3_10059_10114.accept 3 ⟨⟨61440000000,66560000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10059_10083 done_f3_10089_10114 (by decide +kernel)
theorem done_p3_10118 : p3_10118.accept 3 ⟨⟨66560000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10059_10135 : f3_10059_10135.accept 3 ⟨⟨61440000000,71680000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10059_10114 done_p3_10118 (by decide +kernel)
theorem done_p3_10141 : p3_10141.accept 3 ⟨⟨61440000000,64000000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10157 : p3_10157.accept 3 ⟨⟨64000000000,66560000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10141_10168 : f3_10141_10168.accept 3 ⟨⟨61440000000,66560000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10141 done_p3_10157 (by decide +kernel)
theorem done_p3_10172 : p3_10172.accept 3 ⟨⟨61440000000,66560000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10141_10187 : f3_10141_10187.accept 3 ⟨⟨61440000000,66560000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10141_10168 done_p3_10172 (by decide +kernel)
theorem done_p3_10192 : p3_10192.accept 3 ⟨⟨66560000000,71680000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10214 : p3_10214.accept 3 ⟨⟨66560000000,69120000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_10229 : p3_10229.accept 3 ⟨⟨69120000000,71680000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_10214_10238 : f3_10214_10238.accept 3 ⟨⟨66560000000,71680000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_10214 done_p3_10229 (by decide +kernel)
theorem done_f3_10192_10238 : f3_10192_10238.accept 3 ⟨⟨66560000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_10192 done_f3_10214_10238 (by decide +kernel)
theorem done_f3_10141_10238 : f3_10141_10238.accept 3 ⟨⟨61440000000,71680000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_10141_10187 done_f3_10192_10238 (by decide +kernel)
theorem done_f3_10059_10238 : f3_10059_10238.accept 3 ⟨⟨61440000000,71680000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_10059_10135 done_f3_10141_10238 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
