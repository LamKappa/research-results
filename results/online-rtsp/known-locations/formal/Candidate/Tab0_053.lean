import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_6392 : p0_6392.accept 0 ⟨⟨61440000000,66560000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6418 : p0_6418.accept 0 ⟨⟨66560000000,71680000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6392_6429 : f0_6392_6429.accept 0 ⟨⟨61440000000,71680000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6392 done_p0_6418 (by decide +kernel)
theorem done_p0_6435 : p0_6435.accept 0 ⟨⟨61440000000,66560000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6448 : p0_6448.accept 0 ⟨⟨61440000000,66560000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6435_6459 : f0_6435_6459.accept 0 ⟨⟨61440000000,66560000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6435 done_p0_6448 (by decide +kernel)
theorem done_p0_6463 : p0_6463.accept 0 ⟨⟨66560000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6435_6480 : f0_6435_6480.accept 0 ⟨⟨61440000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6435_6459 done_p0_6463 (by decide +kernel)
theorem done_f0_6392_6480 : f0_6392_6480.accept 0 ⟨⟨61440000000,71680000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_6392_6429 done_f0_6435_6480 (by decide +kernel)
theorem done_p0_6485 : p0_6485.accept 0 ⟨⟨71680000000,81920000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6505 : p0_6505.accept 0 ⟨⟨71680000000,76800000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_6520 : p0_6520.accept 0 ⟨⟨76800000000,81920000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_6505_6531 : f0_6505_6531.accept 0 ⟨⟨71680000000,81920000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_6505 done_p0_6520 (by decide +kernel)
theorem done_f0_6485_6531 : f0_6485_6531.accept 0 ⟨⟨71680000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_6485 done_f0_6505_6531 (by decide +kernel)
theorem done_f0_6392_6531 : f0_6392_6531.accept 0 ⟨⟨61440000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_6392_6480 done_f0_6485_6531 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
