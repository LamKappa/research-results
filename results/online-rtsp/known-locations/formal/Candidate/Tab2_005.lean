import Candidate.Sheet2_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_588 : p2_588.accept 2 ⟨⟨61440000000,66560000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_608 : p2_608.accept 2 ⟨⟨61440000000,66560000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_588_616 : f2_588_616.accept 2 ⟨⟨61440000000,66560000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_588 done_p2_608 (by decide +kernel)
theorem done_p2_621 : p2_621.accept 2 ⟨⟨66560000000,69120000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_633 : p2_633.accept 2 ⟨⟨69120000000,71680000000⟩,⟨20480000000,23040000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_651 : p2_651.accept 2 ⟨⟨69120000000,71680000000⟩,⟨23040000000,25600000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_633_662 : f2_633_662.accept 2 ⟨⟨69120000000,71680000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_633 done_p2_651 (by decide +kernel)
theorem done_f2_621_662 : f2_621_662.accept 2 ⟨⟨66560000000,71680000000⟩,⟨20480000000,25600000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_621 done_f2_633_662 (by decide +kernel)
theorem done_p2_667 : p2_667.accept 2 ⟨⟨66560000000,71680000000⟩,⟨25600000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_621_683 : f2_621_683.accept 2 ⟨⟨66560000000,71680000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_621_662 done_p2_667 (by decide +kernel)
theorem done_f2_588_683 : f2_588_683.accept 2 ⟨⟨61440000000,71680000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_588_616 done_f2_621_683 (by decide +kernel)
theorem done_p2_688 : p2_688.accept 2 ⟨⟨61440000000,66560000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_704 : p2_704.accept 2 ⟨⟨66560000000,71680000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_688_716 : f2_688_716.accept 2 ⟨⟨61440000000,71680000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_688 done_p2_704 (by decide +kernel)
theorem done_f2_588_716 : f2_588_716.accept 2 ⟨⟨61440000000,71680000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_588_683 done_f2_688_716 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
