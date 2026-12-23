import Candidate.Sheet0_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_3551 : p0_3551.accept 0 ⟨⟨30720000000,35840000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3566 : p0_3566.accept 0 ⟨⟨30720000000,35840000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3551_3577 : f0_3551_3577.accept 0 ⟨⟨30720000000,35840000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3551 done_p0_3566 (by decide +kernel)
theorem done_p0_3582 : p0_3582.accept 0 ⟨⟨35840000000,40960000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3597 : p0_3597.accept 0 ⟨⟨35840000000,40960000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3582_3608 : f0_3582_3608.accept 0 ⟨⟨35840000000,40960000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_3582 done_p0_3597 (by decide +kernel)
theorem done_f0_3551_3608 : f0_3551_3608.accept 0 ⟨⟨30720000000,40960000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_3551_3577 done_f0_3582_3608 (by decide +kernel)
theorem done_p0_3614 : p0_3614.accept 0 ⟨⟨30720000000,35840000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_3638 : p0_3638.accept 0 ⟨⟨35840000000,40960000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_3614_3653 : f0_3614_3653.accept 0 ⟨⟨30720000000,40960000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_3614 done_p0_3638 (by decide +kernel)
theorem done_f0_3551_3653 : f0_3551_3653.accept 0 ⟨⟨30720000000,40960000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_3551_3608 done_f0_3614_3653 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
