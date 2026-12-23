import Candidate.Sheet5_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_23772 : p5_23772.accept 5 ⟨⟨92160000000,97280000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23787 : p5_23787.accept 5 ⟨⟨92160000000,97280000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23772_23798 : f5_23772_23798.accept 5 ⟨⟨92160000000,97280000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23772 done_p5_23787 (by decide +kernel)
theorem done_p5_23803 : p5_23803.accept 5 ⟨⟨97280000000,102400000000⟩,⟨225280000000,230400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23818 : p5_23818.accept 5 ⟨⟨97280000000,102400000000⟩,⟨230400000000,235520000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23803_23829 : f5_23803_23829.accept 5 ⟨⟨97280000000,102400000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23803 done_p5_23818 (by decide +kernel)
theorem done_f5_23772_23829 : f5_23772_23829.accept 5 ⟨⟨92160000000,102400000000⟩,⟨225280000000,235520000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23772_23798 done_f5_23803_23829 (by decide +kernel)
theorem done_p5_23835 : p5_23835.accept 5 ⟨⟨92160000000,97280000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23850 : p5_23850.accept 5 ⟨⟨92160000000,97280000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23835_23861 : f5_23835_23861.accept 5 ⟨⟨92160000000,97280000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23835 done_p5_23850 (by decide +kernel)
theorem done_p5_23866 : p5_23866.accept 5 ⟨⟨97280000000,102400000000⟩,⟨235520000000,240640000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_23881 : p5_23881.accept 5 ⟨⟨97280000000,102400000000⟩,⟨240640000000,245760000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_23866_23892 : f5_23866_23892.accept 5 ⟨⟨97280000000,102400000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_23866 done_p5_23881 (by decide +kernel)
theorem done_f5_23835_23892 : f5_23835_23892.accept 5 ⟨⟨92160000000,102400000000⟩,⟨235520000000,245760000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_23835_23861 done_f5_23866_23892 (by decide +kernel)
theorem done_f5_23772_23892 : f5_23772_23892.accept 5 ⟨⟨92160000000,102400000000⟩,⟨225280000000,245760000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_23772_23829 done_f5_23835_23892 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
