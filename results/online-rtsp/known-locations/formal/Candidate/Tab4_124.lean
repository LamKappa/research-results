import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_15977 : p4_15977.accept 4 ⟨⟨81920000000,84480000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_15988 : p4_15988.accept 4 ⟨⟨84480000000,87040000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15977_16006 : f4_15977_16006.accept 4 ⟨⟨81920000000,87040000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_15977 done_p4_15988 (by decide +kernel)
theorem done_p4_16010 : p4_16010.accept 4 ⟨⟨81920000000,87040000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_15977_16021 : f4_15977_16021.accept 4 ⟨⟨81920000000,87040000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_15977_16006 done_p4_16010 (by decide +kernel)
theorem done_p4_16027 : p4_16027.accept 4 ⟨⟨87040000000,89600000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16049 : p4_16049.accept 4 ⟨⟨89600000000,92160000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16027_16059 : f4_16027_16059.accept 4 ⟨⟨87040000000,92160000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16027 done_p4_16049 (by decide +kernel)
theorem done_p4_16065 : p4_16065.accept 4 ⟨⟨87040000000,89600000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16081 : p4_16081.accept 4 ⟨⟨89600000000,92160000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16065_16098 : f4_16065_16098.accept 4 ⟨⟨87040000000,92160000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16065 done_p4_16081 (by decide +kernel)
theorem done_f4_16027_16098 : f4_16027_16098.accept 4 ⟨⟨87040000000,92160000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_16027_16059 done_f4_16065_16098 (by decide +kernel)
theorem done_f4_15977_16098 : f4_15977_16098.accept 4 ⟨⟨81920000000,92160000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_15977_16021 done_f4_16027_16098 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
