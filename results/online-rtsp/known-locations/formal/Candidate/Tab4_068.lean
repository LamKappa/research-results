import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_8834 : p4_8834.accept 4 ⟨⟨71680000000,74240000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8849 : p4_8849.accept 4 ⟨⟨74240000000,76800000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8834_8858 : f4_8834_8858.accept 4 ⟨⟨71680000000,76800000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8834 done_p4_8849 (by decide +kernel)
theorem done_p4_8862 : p4_8862.accept 4 ⟨⟨71680000000,76800000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8834_8883 : f4_8834_8883.accept 4 ⟨⟨71680000000,76800000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8834_8858 done_p4_8862 (by decide +kernel)
theorem done_p4_8888 : p4_8888.accept 4 ⟨⟨76800000000,79360000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8899 : p4_8899.accept 4 ⟨⟨79360000000,81920000000⟩,⟨163840000000,166400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8914 : p4_8914.accept 4 ⟨⟨79360000000,81920000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8899_8923 : f4_8899_8923.accept 4 ⟨⟨79360000000,81920000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8899 done_p4_8914 (by decide +kernel)
theorem done_f4_8888_8923 : f4_8888_8923.accept 4 ⟨⟨76800000000,81920000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8888 done_f4_8899_8923 (by decide +kernel)
theorem done_p4_8928 : p4_8928.accept 4 ⟨⟨76800000000,79360000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8952 : p4_8952.accept 4 ⟨⟨79360000000,81920000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8928_8970 : f4_8928_8970.accept 4 ⟨⟨76800000000,81920000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8928 done_p4_8952 (by decide +kernel)
theorem done_f4_8888_8970 : f4_8888_8970.accept 4 ⟨⟨76800000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8888_8923 done_f4_8928_8970 (by decide +kernel)
theorem done_f4_8834_8970 : f4_8834_8970.accept 4 ⟨⟨71680000000,81920000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8834_8883 done_f4_8888_8970 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
