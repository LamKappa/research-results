import Candidate.Sheet5_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_3928 : p5_3928.accept 5 ⟨⟨10240000000,15360000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3943 : p5_3943.accept 5 ⟨⟨10240000000,15360000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3928_3954 : f5_3928_3954.accept 5 ⟨⟨10240000000,15360000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3928 done_p5_3943 (by decide +kernel)
theorem done_p5_3959 : p5_3959.accept 5 ⟨⟨15360000000,20480000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_3974 : p5_3974.accept 5 ⟨⟨15360000000,20480000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3959_3985 : f5_3959_3985.accept 5 ⟨⟨15360000000,20480000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3959 done_p5_3974 (by decide +kernel)
theorem done_f5_3928_3985 : f5_3928_3985.accept 5 ⟨⟨10240000000,20480000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3928_3954 done_f5_3959_3985 (by decide +kernel)
theorem done_p5_3991 : p5_3991.accept 5 ⟨⟨10240000000,15360000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4006 : p5_4006.accept 5 ⟨⟨10240000000,15360000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_3991_4017 : f5_3991_4017.accept 5 ⟨⟨10240000000,15360000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_3991 done_p5_4006 (by decide +kernel)
theorem done_p5_4022 : p5_4022.accept 5 ⟨⟨15360000000,20480000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_4037 : p5_4037.accept 5 ⟨⟨15360000000,20480000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_4022_4048 : f5_4022_4048.accept 5 ⟨⟨15360000000,20480000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_4022 done_p5_4037 (by decide +kernel)
theorem done_f5_3991_4048 : f5_3991_4048.accept 5 ⟨⟨10240000000,20480000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_3991_4017 done_f5_4022_4048 (by decide +kernel)
theorem done_f5_3928_4048 : f5_3928_4048.accept 5 ⟨⟨10240000000,20480000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_3928_3985 done_f5_3991_4048 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
