import Candidate.Sheet4_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_10969 : p4_10969.accept 4 ⟨⟨61440000000,66560000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10991 : p4_10991.accept 4 ⟨⟨66560000000,69120000000⟩,⟨256000000000,258560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10998 : p4_10998.accept 4 ⟨⟨66560000000,69120000000⟩,⟨258560000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10991_11017 : f4_10991_11017.accept 4 ⟨⟨66560000000,69120000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10991 done_p4_10998 (by decide +kernel)
theorem done_p4_11021 : p4_11021.accept 4 ⟨⟨69120000000,71680000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10991_11038 : f4_10991_11038.accept 4 ⟨⟨66560000000,71680000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_10991_11017 done_p4_11021 (by decide +kernel)
theorem done_p4_11042 : p4_11042.accept 4 ⟨⟨66560000000,69120000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11049 : p4_11049.accept 4 ⟨⟨69120000000,71680000000⟩,⟨261120000000,263680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11056 : p4_11056.accept 4 ⟨⟨69120000000,70400000000⟩,⟨263680000000,264960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_11069 : p4_11069.accept 4 ⟨⟨69120000000,70400000000⟩,⟨264960000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11056_11080 : f4_11056_11080.accept 4 ⟨⟨69120000000,70400000000⟩,⟨263680000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11056 done_p4_11069 (by decide +kernel)
theorem done_p4_11083 : p4_11083.accept 4 ⟨⟨70400000000,71680000000⟩,⟨263680000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_11056_11089 : f4_11056_11089.accept 4 ⟨⟨69120000000,71680000000⟩,⟨263680000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_11056_11080 done_p4_11083 (by decide +kernel)
theorem done_f4_11049_11089 : f4_11049_11089.accept 4 ⟨⟨69120000000,71680000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_11049 done_f4_11056_11089 (by decide +kernel)
theorem done_f4_11042_11089 : f4_11042_11089.accept 4 ⟨⟨66560000000,71680000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_11042 done_f4_11049_11089 (by decide +kernel)
theorem done_f4_10991_11089 : f4_10991_11089.accept 4 ⟨⟨66560000000,71680000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_10991_11038 done_f4_11042_11089 (by decide +kernel)
theorem done_f4_10969_11089 : f4_10969_11089.accept 4 ⟨⟨61440000000,71680000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_10969 done_f4_10991_11089 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
