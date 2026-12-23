import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_5929 : p2_5929.accept 2 ⟨⟨81920000000,87040000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5944 : p2_5944.accept 2 ⟨⟨81920000000,87040000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5929_5955 : f2_5929_5955.accept 2 ⟨⟨81920000000,87040000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5929 done_p2_5944 (by decide +kernel)
theorem done_p2_5959 : p2_5959.accept 2 ⟨⟨87040000000,92160000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5929_5970 : f2_5929_5970.accept 2 ⟨⟨81920000000,92160000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5929_5955 done_p2_5959 (by decide +kernel)
theorem done_p2_5976 : p2_5976.accept 2 ⟨⟨81920000000,87040000000⟩,⟨92160000000,97280000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_5993 : p2_5993.accept 2 ⟨⟨81920000000,87040000000⟩,⟨97280000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5976_6004 : f2_5976_6004.accept 2 ⟨⟨81920000000,87040000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_5976 done_p2_5993 (by decide +kernel)
theorem done_p2_6009 : p2_6009.accept 2 ⟨⟨87040000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_5976_6029 : f2_5976_6029.accept 2 ⟨⟨81920000000,92160000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5976_6004 done_p2_6009 (by decide +kernel)
theorem done_f2_5929_6029 : f2_5929_6029.accept 2 ⟨⟨81920000000,92160000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_5929_5970 done_f2_5976_6029 (by decide +kernel)
theorem done_p2_6035 : p2_6035.accept 2 ⟨⟨92160000000,97280000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6052 : p2_6052.accept 2 ⟨⟨97280000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6035_6059 : f2_6035_6059.accept 2 ⟨⟨92160000000,102400000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6035 done_p2_6052 (by decide +kernel)
theorem done_p2_6064 : p2_6064.accept 2 ⟨⟨92160000000,97280000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_6081 : p2_6081.accept 2 ⟨⟨97280000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_6064_6096 : f2_6064_6096.accept 2 ⟨⟨92160000000,102400000000⟩,⟨92160000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_6064 done_p2_6081 (by decide +kernel)
theorem done_f2_6035_6096 : f2_6035_6096.accept 2 ⟨⟨92160000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_6035_6059 done_f2_6064_6096 (by decide +kernel)
theorem done_f2_5929_6096 : f2_5929_6096.accept 2 ⟨⟨81920000000,102400000000⟩,⟨81920000000,102400000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_5929_6029 done_f2_6035_6096 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
