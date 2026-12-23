import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_8573 : p4_8573.accept 4 ⟨⟨61440000000,64000000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8588 : p4_8588.accept 4 ⟨⟨64000000000,66560000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8573_8599 : f4_8573_8599.accept 4 ⟨⟨61440000000,66560000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8573 done_p4_8588 (by decide +kernel)
theorem done_p4_8603 : p4_8603.accept 4 ⟨⟨61440000000,64000000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8613 : p4_8613.accept 4 ⟨⟨64000000000,66560000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8603_8628 : f4_8603_8628.accept 4 ⟨⟨61440000000,66560000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8603 done_p4_8613 (by decide +kernel)
theorem done_f4_8573_8628 : f4_8573_8628.accept 4 ⟨⟨61440000000,66560000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8573_8599 done_f4_8603_8628 (by decide +kernel)
theorem done_p4_8634 : p4_8634.accept 4 ⟨⟨66560000000,69120000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8651 : p4_8651.accept 4 ⟨⟨69120000000,71680000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8634_8670 : f4_8634_8670.accept 4 ⟨⟨66560000000,71680000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8634 done_p4_8651 (by decide +kernel)
theorem done_p4_8675 : p4_8675.accept 4 ⟨⟨66560000000,69120000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8690 : p4_8690.accept 4 ⟨⟨69120000000,71680000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8675_8701 : f4_8675_8701.accept 4 ⟨⟨66560000000,71680000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8675 done_p4_8690 (by decide +kernel)
theorem done_f4_8634_8701 : f4_8634_8701.accept 4 ⟨⟨66560000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8634_8670 done_f4_8675_8701 (by decide +kernel)
theorem done_f4_8573_8701 : f4_8573_8701.accept 4 ⟨⟨61440000000,71680000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8573_8628 done_f4_8634_8701 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
