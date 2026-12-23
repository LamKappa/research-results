import Candidate.Sheet3_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_8145 : p3_8145.accept 3 ⟨⟨61440000000,71680000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8171 : p3_8171.accept 3 ⟨⟨61440000000,66560000000⟩,⟨51200000000,56320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8185 : p3_8185.accept 3 ⟨⟨61440000000,66560000000⟩,⟨56320000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8171_8201 : f3_8171_8201.accept 3 ⟨⟨61440000000,66560000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8171 done_p3_8185 (by decide +kernel)
theorem done_p3_8205 : p3_8205.accept 3 ⟨⟨66560000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8171_8218 : f3_8171_8218.accept 3 ⟨⟨61440000000,71680000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8171_8201 done_p3_8205 (by decide +kernel)
theorem done_f3_8145_8218 : f3_8145_8218.accept 3 ⟨⟨61440000000,71680000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8145 done_f3_8171_8218 (by decide +kernel)
theorem done_p3_8223 : p3_8223.accept 3 ⟨⟨71680000000,81920000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_8239 : p3_8239.accept 3 ⟨⟨71680000000,81920000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_8223_8259 : f3_8223_8259.accept 3 ⟨⟨71680000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_8223 done_p3_8239 (by decide +kernel)
theorem done_f3_8145_8259 : f3_8145_8259.accept 3 ⟨⟨61440000000,81920000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_8145_8218 done_f3_8223_8259 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
