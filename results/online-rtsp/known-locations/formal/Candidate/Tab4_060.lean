import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_7833 : p4_7833.accept 4 ⟨⟨40960000000,46080000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7856 : p4_7856.accept 4 ⟨⟨40960000000,46080000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7833_7867 : f4_7833_7867.accept 4 ⟨⟨40960000000,46080000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7833 done_p4_7856 (by decide +kernel)
theorem done_p4_7873 : p4_7873.accept 4 ⟨⟨46080000000,48640000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7892 : p4_7892.accept 4 ⟨⟨48640000000,51200000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7873_7907 : f4_7873_7907.accept 4 ⟨⟨46080000000,51200000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_7873 done_p4_7892 (by decide +kernel)
theorem done_p4_7911 : p4_7911.accept 4 ⟨⟨46080000000,51200000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7873_7930 : f4_7873_7930.accept 4 ⟨⟨46080000000,51200000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7873_7907 done_p4_7911 (by decide +kernel)
theorem done_f4_7833_7930 : f4_7833_7930.accept 4 ⟨⟨40960000000,51200000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_7833_7867 done_f4_7873_7930 (by decide +kernel)
theorem done_p4_7936 : p4_7936.accept 4 ⟨⟨40960000000,46080000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7951 : p4_7951.accept 4 ⟨⟨40960000000,46080000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7936_7960 : f4_7936_7960.accept 4 ⟨⟨40960000000,46080000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7936 done_p4_7951 (by decide +kernel)
theorem done_p4_7964 : p4_7964.accept 4 ⟨⟨46080000000,51200000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_7982 : p4_7982.accept 4 ⟨⟨46080000000,51200000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_7964_7999 : f4_7964_7999.accept 4 ⟨⟨46080000000,51200000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_7964 done_p4_7982 (by decide +kernel)
theorem done_f4_7936_7999 : f4_7936_7999.accept 4 ⟨⟨40960000000,51200000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_7936_7960 done_f4_7964_7999 (by decide +kernel)
theorem done_f4_7833_7999 : f4_7833_7999.accept 4 ⟨⟨40960000000,51200000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_7833_7930 done_f4_7936_7999 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
