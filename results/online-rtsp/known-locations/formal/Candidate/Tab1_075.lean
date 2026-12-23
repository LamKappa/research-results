import Candidate.Sheet1_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_9141 : p1_9141.accept 1 ⟨⟨76800000000,79360000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9163 : p1_9163.accept 1 ⟨⟨76800000000,79360000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9141_9174 : f1_9141_9174.accept 1 ⟨⟨76800000000,79360000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9141 done_p1_9163 (by decide +kernel)
theorem done_p1_9179 : p1_9179.accept 1 ⟨⟨79360000000,81920000000⟩,⟨81920000000,84480000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9194 : p1_9194.accept 1 ⟨⟨79360000000,81920000000⟩,⟨84480000000,87040000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9179_9205 : f1_9179_9205.accept 1 ⟨⟨79360000000,81920000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_9179 done_p1_9194 (by decide +kernel)
theorem done_f1_9141_9205 : f1_9141_9205.accept 1 ⟨⟨76800000000,81920000000⟩,⟨81920000000,87040000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_9141_9174 done_f1_9179_9205 (by decide +kernel)
theorem done_p1_9211 : p1_9211.accept 1 ⟨⟨76800000000,79360000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_9234 : p1_9234.accept 1 ⟨⟨79360000000,81920000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_9211_9256 : f1_9211_9256.accept 1 ⟨⟨76800000000,81920000000⟩,⟨87040000000,92160000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_9211 done_p1_9234 (by decide +kernel)
theorem done_f1_9141_9256 : f1_9141_9256.accept 1 ⟨⟨76800000000,81920000000⟩,⟨81920000000,92160000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_9141_9205 done_f1_9211_9256 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
