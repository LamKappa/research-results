import Candidate.Sheet1_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_10166 : p1_10166.accept 1 ⟨⟨40960000000,51200000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10189 : p1_10189.accept 1 ⟨⟨40960000000,51200000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10166_10205 : f1_10166_10205.accept 1 ⟨⟨40960000000,51200000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10166 done_p1_10189 (by decide +kernel)
theorem done_p1_10210 : p1_10210.accept 1 ⟨⟨51200000000,61440000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10229 : p1_10229.accept 1 ⟨⟨51200000000,61440000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10210_10242 : f1_10210_10242.accept 1 ⟨⟨51200000000,61440000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10210 done_p1_10229 (by decide +kernel)
theorem done_f1_10166_10242 : f1_10166_10242.accept 1 ⟨⟨40960000000,61440000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10166_10205 done_f1_10210_10242 (by decide +kernel)
theorem done_p1_10249 : p1_10249.accept 1 ⟨⟨40960000000,46080000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10269 : p1_10269.accept 1 ⟨⟨46080000000,51200000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10249_10273 : f1_10249_10273.accept 1 ⟨⟨40960000000,51200000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_10249 done_p1_10269 (by decide +kernel)
theorem done_p1_10278 : p1_10278.accept 1 ⟨⟨40960000000,51200000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10249_10296 : f1_10249_10296.accept 1 ⟨⟨40960000000,51200000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10249_10273 done_p1_10278 (by decide +kernel)
theorem done_p1_10301 : p1_10301.accept 1 ⟨⟨51200000000,61440000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_10316 : p1_10316.accept 1 ⟨⟨51200000000,61440000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_10301_10325 : f1_10301_10325.accept 1 ⟨⟨51200000000,61440000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_10301 done_p1_10316 (by decide +kernel)
theorem done_f1_10249_10325 : f1_10249_10325.accept 1 ⟨⟨40960000000,61440000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_10249_10296 done_f1_10301_10325 (by decide +kernel)
theorem done_f1_10166_10325 : f1_10166_10325.accept 1 ⟨⟨40960000000,61440000000⟩,⟨163840000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_10166_10242 done_f1_10249_10325 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
