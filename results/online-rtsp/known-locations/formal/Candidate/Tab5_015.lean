import Candidate.Sheet5_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p5_1913 : p5_1913.accept 5 ⟨⟨15360000000,17920000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1928 : p5_1928.accept 5 ⟨⟨15360000000,17920000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1913_1939 : f5_1913_1939.accept 5 ⟨⟨15360000000,17920000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1913 done_p5_1928 (by decide +kernel)
theorem done_p5_1944 : p5_1944.accept 5 ⟨⟨17920000000,20480000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1959 : p5_1959.accept 5 ⟨⟨17920000000,20480000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1944_1970 : f5_1944_1970.accept 5 ⟨⟨17920000000,20480000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1944 done_p5_1959 (by decide +kernel)
theorem done_f5_1913_1970 : f5_1913_1970.accept 5 ⟨⟨15360000000,20480000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1913_1939 done_f5_1944_1970 (by decide +kernel)
theorem done_p5_1976 : p5_1976.accept 5 ⟨⟨15360000000,17920000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_1991 : p5_1991.accept 5 ⟨⟨15360000000,17920000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_1976_2002 : f5_1976_2002.accept 5 ⟨⟨15360000000,17920000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_1976 done_p5_1991 (by decide +kernel)
theorem done_p5_2007 : p5_2007.accept 5 ⟨⟨17920000000,20480000000⟩,⟨35840000000,38400000000⟩⟩=true :=
  by decide +kernel
theorem done_p5_2022 : p5_2022.accept 5 ⟨⟨17920000000,20480000000⟩,⟨38400000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f5_2007_2033 : f5_2007_2033.accept 5 ⟨⟨17920000000,20480000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p5_2007 done_p5_2022 (by decide +kernel)
theorem done_f5_1976_2033 : f5_1976_2033.accept 5 ⟨⟨15360000000,20480000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f5_1976_2002 done_f5_2007_2033 (by decide +kernel)
theorem done_f5_1913_2033 : f5_1913_2033.accept 5 ⟨⟨15360000000,20480000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f5_1913_1970 done_f5_1976_2033 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
