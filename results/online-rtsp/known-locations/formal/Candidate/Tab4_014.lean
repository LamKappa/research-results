import Candidate.Sheet4_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_1910 : p4_1910.accept 4 ⟨⟨40960000000,46080000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1925 : p4_1925.accept 4 ⟨⟨40960000000,46080000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1910_1938 : f4_1910_1938.accept 4 ⟨⟨40960000000,46080000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1910 done_p4_1925 (by decide +kernel)
theorem done_p4_1943 : p4_1943.accept 4 ⟨⟨46080000000,51200000000⟩,⟨61440000000,66560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_1958 : p4_1958.accept 4 ⟨⟨46080000000,51200000000⟩,⟨66560000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_1943_1969 : f4_1943_1969.accept 4 ⟨⟨46080000000,51200000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_1943 done_p4_1958 (by decide +kernel)
theorem done_f4_1910_1969 : f4_1910_1969.accept 4 ⟨⟨40960000000,51200000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_1910_1938 done_f4_1943_1969 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
