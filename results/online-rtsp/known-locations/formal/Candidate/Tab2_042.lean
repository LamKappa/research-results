import Candidate.Sheet2_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_4796 : p2_4796.accept 2 ⟨⟨122880000000,133120000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4820 : p2_4820.accept 2 ⟨⟨133120000000,143360000000⟩,⟨0,10240000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4796_4843 : f2_4796_4843.accept 2 ⟨⟨122880000000,143360000000⟩,⟨0,10240000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4796 done_p2_4820 (by decide +kernel)
theorem done_p2_4849 : p2_4849.accept 2 ⟨⟨122880000000,128000000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4866 : p2_4866.accept 2 ⟨⟨128000000000,130560000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4870 : p2_4870.accept 2 ⟨⟨130560000000,133120000000⟩,⟨10240000000,12800000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4876 : p2_4876.accept 2 ⟨⟨130560000000,131840000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4882 : p2_4882.accept 2 ⟨⟨131840000000,133120000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4876_4906 : f2_4876_4906.accept 2 ⟨⟨130560000000,133120000000⟩,⟨12800000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4876 done_p2_4882 (by decide +kernel)
theorem done_f2_4870_4906 : f2_4870_4906.accept 2 ⟨⟨130560000000,133120000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4870 done_f2_4876_4906 (by decide +kernel)
theorem done_f2_4866_4906 : f2_4866_4906.accept 2 ⟨⟨128000000000,133120000000⟩,⟨10240000000,15360000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4866 done_f2_4870_4906 (by decide +kernel)
theorem done_p2_4910 : p2_4910.accept 2 ⟨⟨128000000000,130560000000⟩,⟨15360000000,17920000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4916 : p2_4916.accept 2 ⟨⟨128000000000,130560000000⟩,⟨17920000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4910_4936 : f2_4910_4936.accept 2 ⟨⟨128000000000,130560000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_p2_4910 done_p2_4916 (by decide +kernel)
theorem done_p2_4939 : p2_4939.accept 2 ⟨⟨130560000000,133120000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4910_4943 : f2_4910_4943.accept 2 ⟨⟨128000000000,133120000000⟩,⟨15360000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4910_4936 done_p2_4939 (by decide +kernel)
theorem done_f2_4866_4943 : f2_4866_4943.accept 2 ⟨⟨128000000000,133120000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4866_4906 done_f2_4910_4943 (by decide +kernel)
theorem done_f2_4849_4943 : f2_4849_4943.accept 2 ⟨⟨122880000000,133120000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4849 done_f2_4866_4943 (by decide +kernel)
theorem done_p2_4950 : p2_4950.accept 2 ⟨⟨133120000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4849_4968 : f2_4849_4968.accept 2 ⟨⟨122880000000,143360000000⟩,⟨10240000000,20480000000⟩⟩=true :=
  joinCheck (b:=false) done_f2_4849_4943 done_p2_4950 (by decide +kernel)
theorem done_f2_4796_4968 : f2_4796_4968.accept 2 ⟨⟨122880000000,143360000000⟩,⟨0,20480000000⟩⟩=true :=
  joinCheck (b:=true) done_f2_4796_4843 done_f2_4849_4968 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
