import Candidate.Sheet5_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_6684 : p5_6684.accept 5 ⟨⟨20480000000,23040000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6699 : p5_6699.accept 5 ⟨⟨20480000000,23040000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6684_6710 : f5_6684_6710.accept 5 ⟨⟨20480000000,23040000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6684 done_p5_6699 (by decide +kernel)
theorem done_p5_6715 : p5_6715.accept 5 ⟨⟨23040000000,25600000000⟩,⟨61440000000,64000000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6730 : p5_6730.accept 5 ⟨⟨23040000000,25600000000⟩,⟨64000000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6715_6741 : f5_6715_6741.accept 5 ⟨⟨23040000000,25600000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6715 done_p5_6730 (by decide +kernel)
theorem done_f5_6684_6741 : f5_6684_6741.accept 5 ⟨⟨20480000000,25600000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6684_6710 done_f5_6715_6741 (by decide +kernel)
theorem done_p5_6747 : p5_6747.accept 5 ⟨⟨20480000000,23040000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6762 : p5_6762.accept 5 ⟨⟨20480000000,23040000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6747_6773 : f5_6747_6773.accept 5 ⟨⟨20480000000,23040000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6747 done_p5_6762 (by decide +kernel)
theorem done_p5_6778 : p5_6778.accept 5 ⟨⟨23040000000,25600000000⟩,⟨66560000000,69120000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_6793 : p5_6793.accept 5 ⟨⟨23040000000,25600000000⟩,⟨69120000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_6778_6804 : f5_6778_6804.accept 5 ⟨⟨23040000000,25600000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_6778 done_p5_6793 (by decide +kernel)
theorem done_f5_6747_6804 : f5_6747_6804.accept 5 ⟨⟨20480000000,25600000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_6747_6773 done_f5_6778_6804 (by decide +kernel)
theorem done_f5_6684_6804 : f5_6684_6804.accept 5 ⟨⟨20480000000,25600000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_6684_6741 done_f5_6747_6804 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
