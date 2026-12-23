import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_12841 : p4_12841.accept 4 ⟨⟨122880000000,133120000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12853 : p4_12853.accept 4 ⟨⟨122880000000,133120000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12841_12866 : f4_12841_12866.accept 4 ⟨⟨122880000000,133120000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12841 done_p4_12853 (by decide +kernel)
theorem done_p4_12871 : p4_12871.accept 4 ⟨⟨133120000000,143360000000⟩,⟨40960000000,51200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12894 : p4_12894.accept 4 ⟨⟨133120000000,143360000000⟩,⟨51200000000,61440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12871_12909 : f4_12871_12909.accept 4 ⟨⟨133120000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12871 done_p4_12894 (by decide +kernel)
theorem done_f4_12841_12909 : f4_12841_12909.accept 4 ⟨⟨122880000000,143360000000⟩,⟨40960000000,61440000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12841_12866 done_f4_12871_12909 (by decide +kernel)
theorem done_p4_12915 : p4_12915.accept 4 ⟨⟨122880000000,133120000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12934 : p4_12934.accept 4 ⟨⟨122880000000,133120000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12915_12949 : f4_12915_12949.accept 4 ⟨⟨122880000000,133120000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12915 done_p4_12934 (by decide +kernel)
theorem done_p4_12954 : p4_12954.accept 4 ⟨⟨133120000000,143360000000⟩,⟨61440000000,71680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_12969 : p4_12969.accept 4 ⟨⟨133120000000,143360000000⟩,⟨71680000000,81920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_12954_12982 : f4_12954_12982.accept 4 ⟨⟨133120000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_12954 done_p4_12969 (by decide +kernel)
theorem done_f4_12915_12982 : f4_12915_12982.accept 4 ⟨⟨122880000000,143360000000⟩,⟨61440000000,81920000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_12915_12949 done_f4_12954_12982 (by decide +kernel)
theorem done_f4_12841_12982 : f4_12841_12982.accept 4 ⟨⟨122880000000,143360000000⟩,⟨40960000000,81920000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_12841_12909 done_f4_12915_12982 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
