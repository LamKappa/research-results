import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_23901 : p5_23901.accept 5 ⟨⟨102400000000,107520000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23916 : p5_23916.accept 5 ⟨⟨102400000000,107520000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23901_23927 : f5_23901_23927.accept 5 ⟨⟨102400000000,107520000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23901 done_p5_23916 (by decide +kernel)
theorem done_p5_23932 : p5_23932.accept 5 ⟨⟨107520000000,112640000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23947 : p5_23947.accept 5 ⟨⟨107520000000,112640000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23932_23958 : f5_23932_23958.accept 5 ⟨⟨107520000000,112640000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23932 done_p5_23947 (by decide +kernel)
theorem done_f5_23901_23958 : f5_23901_23958.accept 5 ⟨⟨102400000000,112640000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23901_23927 done_f5_23932_23958 (by decide +kernel)
theorem done_p5_23964 : p5_23964.accept 5 ⟨⟨102400000000,107520000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23979 : p5_23979.accept 5 ⟨⟨102400000000,107520000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23964_23990 : f5_23964_23990.accept 5 ⟨⟨102400000000,107520000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23964 done_p5_23979 (by decide +kernel)
theorem done_p5_23995 : p5_23995.accept 5 ⟨⟨107520000000,112640000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_24010 : p5_24010.accept 5 ⟨⟨107520000000,112640000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23995_24021 : f5_23995_24021.accept 5 ⟨⟨107520000000,112640000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23995 done_p5_24010 (by decide +kernel)
theorem done_f5_23964_24021 : f5_23964_24021.accept 5 ⟨⟨102400000000,112640000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23964_23990 done_f5_23995_24021 (by decide +kernel)
theorem done_f5_23901_24021 : f5_23901_24021.accept 5 ⟨⟨102400000000,112640000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_23901_23958 done_f5_23964_24021 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
