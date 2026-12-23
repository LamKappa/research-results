import Candidate.Sheet5_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_10850 : p5_10850.accept 5 ⟨⟨61440000000,71680000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10866 : p5_10866.accept 5 ⟨⟨61440000000,66560000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10874 : p5_10874.accept 5 ⟨⟨61440000000,66560000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10866_10891 : f5_10866_10891.accept 5 ⟨⟨61440000000,66560000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10866 done_p5_10874 (by decide +kernel)
theorem done_p5_10895 : p5_10895.accept 5 ⟨⟨66560000000,71680000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10866_10908 : f5_10866_10908.accept 5 ⟨⟨61440000000,71680000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10866_10891 done_p5_10895 (by decide +kernel)
theorem done_f5_10850_10908 : f5_10850_10908.accept 5 ⟨⟨61440000000,71680000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10850 done_f5_10866_10908 (by decide +kernel)
theorem done_p5_10913 : p5_10913.accept 5 ⟨⟨71680000000,81920000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_10928 : p5_10928.accept 5 ⟨⟨71680000000,81920000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_10913_10945 : f5_10913_10945.accept 5 ⟨⟨71680000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_10913 done_p5_10928 (by decide +kernel)
theorem done_f5_10850_10945 : f5_10850_10945.accept 5 ⟨⟨61440000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_10850_10908 done_f5_10913_10945 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
