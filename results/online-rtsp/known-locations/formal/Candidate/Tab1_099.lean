import Candidate.Sheet1_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_11944 : p1_11944.accept 1 ⟨⟨122880000000,133120000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_11961 : p1_11961.accept 1 ⟨⟨122880000000,133120000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11944_11978 : f1_11944_11978.accept 1 ⟨⟨122880000000,133120000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_11944 done_p1_11961 (by decide +kernel)
theorem done_p1_11983 : p1_11983.accept 1 ⟨⟨133120000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11944_12005 : f1_11944_12005.accept 1 ⟨⟨122880000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11944_11978 done_p1_11983 (by decide +kernel)
theorem done_p1_12011 : p1_12011.accept 1 ⟨⟨122880000000,133120000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_12028 : p1_12028.accept 1 ⟨⟨122880000000,133120000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12011_12045 : f1_12011_12045.accept 1 ⟨⟨122880000000,133120000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_12011 done_p1_12028 (by decide +kernel)
theorem done_p1_12050 : p1_12050.accept 1 ⟨⟨133120000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_12011_12062 : f1_12011_12062.accept 1 ⟨⟨122880000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_12011_12045 done_p1_12050 (by decide +kernel)
theorem done_f1_11944_12062 : f1_11944_12062.accept 1 ⟨⟨122880000000,143360000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_11944_12005 done_f1_12011_12062 (by decide +kernel)
theorem done_p1_12066 : p1_12066.accept 1 ⟨⟨143360000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_11944_12081 : f1_11944_12081.accept 1 ⟨⟨122880000000,163840000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_11944_12062 done_p1_12066 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
