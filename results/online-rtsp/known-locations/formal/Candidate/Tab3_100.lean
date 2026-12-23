import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_12869 : p3_12869.accept 3 ⟨⟨40960000000,46080000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12888 : p3_12888.accept 3 ⟨⟨40960000000,46080000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12869_12901 : f3_12869_12901.accept 3 ⟨⟨40960000000,46080000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12869 done_p3_12888 (by decide +kernel)
theorem done_p3_12906 : p3_12906.accept 3 ⟨⟨46080000000,51200000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12919 : p3_12919.accept 3 ⟨⟨46080000000,51200000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12906_12930 : f3_12906_12930.accept 3 ⟨⟨46080000000,51200000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12906 done_p3_12919 (by decide +kernel)
theorem done_f3_12869_12930 : f3_12869_12930.accept 3 ⟨⟨40960000000,51200000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12869_12901 done_f3_12906_12930 (by decide +kernel)
theorem done_p3_12936 : p3_12936.accept 3 ⟨⟨40960000000,46080000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12955 : p3_12955.accept 3 ⟨⟨40960000000,46080000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12936_12964 : f3_12936_12964.accept 3 ⟨⟨40960000000,46080000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12936 done_p3_12955 (by decide +kernel)
theorem done_p3_12968 : p3_12968.accept 3 ⟨⟨46080000000,51200000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_12982 : p3_12982.accept 3 ⟨⟨46080000000,51200000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_12968_12993 : f3_12968_12993.accept 3 ⟨⟨46080000000,51200000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_12968 done_p3_12982 (by decide +kernel)
theorem done_f3_12936_12993 : f3_12936_12993.accept 3 ⟨⟨40960000000,51200000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_12936_12964 done_f3_12968_12993 (by decide +kernel)
theorem done_f3_12869_12993 : f3_12869_12993.accept 3 ⟨⟨40960000000,51200000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_12869_12930 done_f3_12936_12993 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
