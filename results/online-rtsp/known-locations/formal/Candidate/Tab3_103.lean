import Candidate.Sheet3_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_13305 : p3_13305.accept 3 ⟨⟨51200000000,56320000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13330 : p3_13330.accept 3 ⟨⟨56320000000,61440000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13345 : p3_13345.accept 3 ⟨⟨56320000000,61440000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13330_13356 : f3_13330_13356.accept 3 ⟨⟨56320000000,61440000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13330 done_p3_13345 (by decide +kernel)
theorem done_f3_13305_13356 : f3_13305_13356.accept 3 ⟨⟨51200000000,61440000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_13305 done_f3_13330_13356 (by decide +kernel)
theorem done_p3_13362 : p3_13362.accept 3 ⟨⟨51200000000,56320000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13389 : p3_13389.accept 3 ⟨⟨56320000000,61440000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_13404 : p3_13404.accept 3 ⟨⟨56320000000,61440000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_13389_13415 : f3_13389_13415.accept 3 ⟨⟨56320000000,61440000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_13389 done_p3_13404 (by decide +kernel)
theorem done_f3_13362_13415 : f3_13362_13415.accept 3 ⟨⟨51200000000,61440000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_13362 done_f3_13389_13415 (by decide +kernel)
theorem done_f3_13305_13415 : f3_13305_13415.accept 3 ⟨⟨51200000000,61440000000⟩,⟨184320000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_13305_13356 done_f3_13362_13415 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
