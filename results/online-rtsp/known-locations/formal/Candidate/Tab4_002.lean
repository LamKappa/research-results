import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_329 : p4_329.accept 4 ⟨⟨20480000000,30720000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_350 : p4_350.accept 4 ⟨⟨30720000000,40960000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_369 : p4_369.accept 4 ⟨⟨30720000000,35840000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_386 : p4_386.accept 4 ⟨⟨35840000000,40960000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_369_400 : f4_369_400.accept 4 ⟨⟨30720000000,40960000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_369 done_p4_386 (by decide +kernel)
theorem done_f4_350_400 : f4_350_400.accept 4 ⟨⟨30720000000,40960000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_350 done_f4_369_400 (by decide +kernel)
theorem done_f4_329_400 : f4_329_400.accept 4 ⟨⟨20480000000,40960000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_329 done_f4_350_400 (by decide +kernel)
theorem done_p4_404 : p4_404.accept 4 ⟨⟨20480000000,30720000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_425 : p4_425.accept 4 ⟨⟨30720000000,35840000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_440 : p4_440.accept 4 ⟨⟨35840000000,40960000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_425_456 : f4_425_456.accept 4 ⟨⟨30720000000,40960000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_425 done_p4_440 (by decide +kernel)
theorem done_p4_460 : p4_460.accept 4 ⟨⟨30720000000,35840000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_471 : p4_471.accept 4 ⟨⟨35840000000,40960000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_460_487 : f4_460_487.accept 4 ⟨⟨30720000000,40960000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_460 done_p4_471 (by decide +kernel)
theorem done_f4_425_487 : f4_425_487.accept 4 ⟨⟨30720000000,40960000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_425_456 done_f4_460_487 (by decide +kernel)
theorem done_f4_404_487 : f4_404_487.accept 4 ⟨⟨20480000000,40960000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_404 done_f4_425_487 (by decide +kernel)
theorem done_f4_329_487 : f4_329_487.accept 4 ⟨⟨20480000000,40960000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_329_400 done_f4_404_487 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
