import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_1975 : p4_1975.accept 4 ⟨⟨40960000000,43520000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1987 : p4_1987.accept 4 ⟨⟨43520000000,46080000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1975_2004 : f4_1975_2004.accept 4 ⟨⟨40960000000,46080000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_1975 done_p4_1987 (by decide +kernel)
theorem done_p4_2009 : p4_2009.accept 4 ⟨⟨40960000000,43520000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2020 : p4_2020.accept 4 ⟨⟨43520000000,46080000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2009_2041 : f4_2009_2041.accept 4 ⟨⟨40960000000,46080000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2009 done_p4_2020 (by decide +kernel)
theorem done_f4_1975_2041 : f4_1975_2041.accept 4 ⟨⟨40960000000,46080000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_1975_2004 done_f4_2009_2041 (by decide +kernel)
theorem done_p4_2047 : p4_2047.accept 4 ⟨⟨46080000000,48640000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2068 : p4_2068.accept 4 ⟨⟨48640000000,51200000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2047_2077 : f4_2047_2077.accept 4 ⟨⟨46080000000,51200000000⟩,⟨71680000000,76800000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2047 done_p4_2068 (by decide +kernel)
theorem done_p4_2083 : p4_2083.accept 4 ⟨⟨46080000000,48640000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2102 : p4_2102.accept 4 ⟨⟨48640000000,51200000000⟩,⟨76800000000,79360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_2115 : p4_2115.accept 4 ⟨⟨48640000000,51200000000⟩,⟨79360000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_2102_2126 : f4_2102_2126.accept 4 ⟨⟨48640000000,51200000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_2102 done_p4_2115 (by decide +kernel)
theorem done_f4_2083_2126 : f4_2083_2126.accept 4 ⟨⟨46080000000,51200000000⟩,⟨76800000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_2083 done_f4_2102_2126 (by decide +kernel)
theorem done_f4_2047_2126 : f4_2047_2126.accept 4 ⟨⟨46080000000,51200000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_2047_2077 done_f4_2083_2126 (by decide +kernel)
theorem done_f4_1975_2126 : f4_1975_2126.accept 4 ⟨⟨40960000000,51200000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_1975_2041 done_f4_2047_2126 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
