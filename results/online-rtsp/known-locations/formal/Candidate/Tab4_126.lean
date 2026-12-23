import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_16211 : p4_16211.accept 4 ⟨⟨92160000000,94720000000⟩,⟨163840000000,166400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16236 : p4_16236.accept 4 ⟨⟨92160000000,94720000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16211_16240 : f4_16211_16240.accept 4 ⟨⟨92160000000,94720000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16211 done_p4_16236 (by decide +kernel)
theorem done_p4_16246 : p4_16246.accept 4 ⟨⟨94720000000,96000000000⟩,⟨163840000000,166400000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16265 : p4_16265.accept 4 ⟨⟨96000000000,97280000000⟩,⟨163840000000,166400000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16246_16274 : f4_16246_16274.accept 4 ⟨⟨94720000000,97280000000⟩,⟨163840000000,166400000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16246 done_p4_16265 (by decide +kernel)
theorem done_p4_16280 : p4_16280.accept 4 ⟨⟨94720000000,96000000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16304 : p4_16304.accept 4 ⟨⟨96000000000,97280000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16280_16327 : f4_16280_16327.accept 4 ⟨⟨94720000000,97280000000⟩,⟨166400000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16280 done_p4_16304 (by decide +kernel)
theorem done_f4_16246_16327 : f4_16246_16327.accept 4 ⟨⟨94720000000,97280000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_16246_16274 done_f4_16280_16327 (by decide +kernel)
theorem done_f4_16211_16327 : f4_16211_16327.accept 4 ⟨⟨92160000000,97280000000⟩,⟨163840000000,168960000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_16211_16240 done_f4_16246_16327 (by decide +kernel)
theorem done_p4_16331 : p4_16331.accept 4 ⟨⟨92160000000,94720000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16349 : p4_16349.accept 4 ⟨⟨94720000000,97280000000⟩,⟨168960000000,171520000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16371 : p4_16371.accept 4 ⟨⟨94720000000,97280000000⟩,⟨171520000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16349_16382 : f4_16349_16382.accept 4 ⟨⟨94720000000,97280000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16349 done_p4_16371 (by decide +kernel)
theorem done_f4_16331_16382 : f4_16331_16382.accept 4 ⟨⟨92160000000,97280000000⟩,⟨168960000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16331 done_f4_16349_16382 (by decide +kernel)
theorem done_f4_16211_16382 : f4_16211_16382.accept 4 ⟨⟨92160000000,97280000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_16211_16327 done_f4_16331_16382 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
