import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_11695 : p5_11695.accept 5 ⟨⟨46080000000,48640000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11710 : p5_11710.accept 5 ⟨⟨46080000000,48640000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11695_11721 : f5_11695_11721.accept 5 ⟨⟨46080000000,48640000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11695 done_p5_11710 (by decide +kernel)
theorem done_p5_11726 : p5_11726.accept 5 ⟨⟨48640000000,51200000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11741 : p5_11741.accept 5 ⟨⟨48640000000,51200000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11726_11752 : f5_11726_11752.accept 5 ⟨⟨48640000000,51200000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11726 done_p5_11741 (by decide +kernel)
theorem done_f5_11695_11752 : f5_11695_11752.accept 5 ⟨⟨46080000000,51200000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11695_11721 done_f5_11726_11752 (by decide +kernel)
theorem done_p5_11758 : p5_11758.accept 5 ⟨⟨46080000000,48640000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11773 : p5_11773.accept 5 ⟨⟨46080000000,48640000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11758_11784 : f5_11758_11784.accept 5 ⟨⟨46080000000,48640000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11758 done_p5_11773 (by decide +kernel)
theorem done_p5_11789 : p5_11789.accept 5 ⟨⟨48640000000,51200000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_11804 : p5_11804.accept 5 ⟨⟨48640000000,51200000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_11789_11813 : f5_11789_11813.accept 5 ⟨⟨48640000000,51200000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_11789 done_p5_11804 (by decide +kernel)
theorem done_f5_11758_11813 : f5_11758_11813.accept 5 ⟨⟨46080000000,51200000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_11758_11784 done_f5_11789_11813 (by decide +kernel)
theorem done_f5_11695_11813 : f5_11695_11813.accept 5 ⟨⟨46080000000,51200000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_11695_11752 done_f5_11758_11813 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
