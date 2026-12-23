import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_23218 : p4_23218.accept 4 ⟨⟨92160000000,94720000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23236 : p4_23236.accept 4 ⟨⟨94720000000,97280000000⟩,⟨245760000000,248320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23251 : p4_23251.accept 4 ⟨⟨94720000000,97280000000⟩,⟨248320000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23236_23260 : f4_23236_23260.accept 4 ⟨⟨94720000000,97280000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23236 done_p4_23251 (by decide +kernel)
theorem done_f4_23218_23260 : f4_23218_23260.accept 4 ⟨⟨92160000000,97280000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23218 done_f4_23236_23260 (by decide +kernel)
theorem done_p4_23264 : p4_23264.accept 4 ⟨⟨92160000000,97280000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23218_23277 : f4_23218_23277.accept 4 ⟨⟨92160000000,97280000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23218_23260 done_p4_23264 (by decide +kernel)
theorem done_p4_23284 : p4_23284.accept 4 ⟨⟨97280000000,99840000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23305 : p4_23305.accept 4 ⟨⟨99840000000,102400000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23284_23309 : f4_23284_23309.accept 4 ⟨⟨97280000000,102400000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_23284 done_p4_23305 (by decide +kernel)
theorem done_p4_23314 : p4_23314.accept 4 ⟨⟨97280000000,102400000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23284_23328 : f4_23284_23328.accept 4 ⟨⟨97280000000,102400000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23284_23309 done_p4_23314 (by decide +kernel)
theorem done_f4_23218_23328 : f4_23218_23328.accept 4 ⟨⟨92160000000,102400000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_23218_23277 done_f4_23284_23328 (by decide +kernel)
theorem done_p4_23334 : p4_23334.accept 4 ⟨⟨92160000000,97280000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23351 : p4_23351.accept 4 ⟨⟨92160000000,97280000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23334_23370 : f4_23334_23370.accept 4 ⟨⟨92160000000,97280000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23334 done_p4_23351 (by decide +kernel)
theorem done_p4_23375 : p4_23375.accept 4 ⟨⟨97280000000,102400000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_23390 : p4_23390.accept 4 ⟨⟨97280000000,102400000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_23375_23401 : f4_23375_23401.accept 4 ⟨⟨97280000000,102400000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_23375 done_p4_23390 (by decide +kernel)
theorem done_f4_23334_23401 : f4_23334_23401.accept 4 ⟨⟨92160000000,102400000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_23334_23370 done_f4_23375_23401 (by decide +kernel)
theorem done_f4_23218_23401 : f4_23218_23401.accept 4 ⟨⟨92160000000,102400000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_23218_23328 done_f4_23334_23401 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
