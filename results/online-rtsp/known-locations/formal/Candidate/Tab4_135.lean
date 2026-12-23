import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_17310 : p4_17310.accept 4 ⟨⟨92160000000,94720000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17326 : p4_17326.accept 4 ⟨⟨94720000000,97280000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17310_17337 : f4_17310_17337.accept 4 ⟨⟨92160000000,97280000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17310 done_p4_17326 (by decide +kernel)
theorem done_p4_17343 : p4_17343.accept 4 ⟨⟨92160000000,94720000000⟩,⟨199680000000,202240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17358 : p4_17358.accept 4 ⟨⟨92160000000,94720000000⟩,⟨202240000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17343_17369 : f4_17343_17369.accept 4 ⟨⟨92160000000,94720000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17343 done_p4_17358 (by decide +kernel)
theorem done_p4_17373 : p4_17373.accept 4 ⟨⟨94720000000,97280000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17343_17386 : f4_17343_17386.accept 4 ⟨⟨92160000000,97280000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17343_17369 done_p4_17373 (by decide +kernel)
theorem done_f4_17310_17386 : f4_17310_17386.accept 4 ⟨⟨92160000000,97280000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_17310_17337 done_f4_17343_17386 (by decide +kernel)
theorem done_p4_17393 : p4_17393.accept 4 ⟨⟨97280000000,99840000000⟩,⟨194560000000,197120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17406 : p4_17406.accept 4 ⟨⟨97280000000,99840000000⟩,⟨197120000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17393_17425 : f4_17393_17425.accept 4 ⟨⟨97280000000,99840000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17393 done_p4_17406 (by decide +kernel)
theorem done_p4_17430 : p4_17430.accept 4 ⟨⟨99840000000,102400000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17393_17452 : f4_17393_17452.accept 4 ⟨⟨97280000000,102400000000⟩,⟨194560000000,199680000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17393_17425 done_p4_17430 (by decide +kernel)
theorem done_p4_17458 : p4_17458.accept 4 ⟨⟨97280000000,99840000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17481 : p4_17481.accept 4 ⟨⟨99840000000,102400000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17458_17493 : f4_17458_17493.accept 4 ⟨⟨97280000000,102400000000⟩,⟨199680000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17458 done_p4_17481 (by decide +kernel)
theorem done_f4_17393_17493 : f4_17393_17493.accept 4 ⟨⟨97280000000,102400000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_17393_17452 done_f4_17458_17493 (by decide +kernel)
theorem done_f4_17310_17493 : f4_17310_17493.accept 4 ⟨⟨92160000000,102400000000⟩,⟨194560000000,204800000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17310_17386 done_f4_17393_17493 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
