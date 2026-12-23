import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_8363 : p4_8363.accept 4 ⟨⟨51200000000,53760000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8381 : p4_8381.accept 4 ⟨⟨53760000000,56320000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8363_8392 : f4_8363_8392.accept 4 ⟨⟨51200000000,56320000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8363 done_p4_8381 (by decide +kernel)
theorem done_p4_8397 : p4_8397.accept 4 ⟨⟨51200000000,53760000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8416 : p4_8416.accept 4 ⟨⟨53760000000,56320000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8397_8431 : f4_8397_8431.accept 4 ⟨⟨51200000000,56320000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8397 done_p4_8416 (by decide +kernel)
theorem done_f4_8363_8431 : f4_8363_8431.accept 4 ⟨⟨51200000000,56320000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8363_8392 done_f4_8397_8431 (by decide +kernel)
theorem done_p4_8437 : p4_8437.accept 4 ⟨⟨56320000000,61440000000⟩,⟨184320000000,189440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8464 : p4_8464.accept 4 ⟨⟨56320000000,61440000000⟩,⟨189440000000,194560000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8437_8482 : f4_8437_8482.accept 4 ⟨⟨56320000000,61440000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8437 done_p4_8464 (by decide +kernel)
theorem done_f4_8363_8482 : f4_8363_8482.accept 4 ⟨⟨51200000000,61440000000⟩,⟨184320000000,194560000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8363_8431 done_f4_8437_8482 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
