import Candidate.Sheet3_11
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_19897 : p3_19897.accept 3 ⟨⟨122880000000,128000000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19913 : p3_19913.accept 3 ⟨⟨128000000000,133120000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19940 : p3_19940.accept 3 ⟨⟨128000000000,133120000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19913_19957 : f3_19913_19957.accept 3 ⟨⟨128000000000,133120000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19913 done_p3_19940 (by decide +kernel)
theorem done_f3_19897_19957 : f3_19897_19957.accept 3 ⟨⟨122880000000,133120000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19897 done_f3_19913_19957 (by decide +kernel)
theorem done_p3_19963 : p3_19963.accept 3 ⟨⟨122880000000,128000000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_19988 : p3_19988.accept 3 ⟨⟨128000000000,133120000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_20005 : p3_20005.accept 3 ⟨⟨128000000000,133120000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_19988_20016 : f3_19988_20016.accept 3 ⟨⟨128000000000,133120000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_19988 done_p3_20005 (by decide +kernel)
theorem done_f3_19963_20016 : f3_19963_20016.accept 3 ⟨⟨122880000000,133120000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_19963 done_f3_19988_20016 (by decide +kernel)
theorem done_f3_19897_20016 : f3_19897_20016.accept 3 ⟨⟨122880000000,133120000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_19897_19957 done_f3_19963_20016 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
