import Candidate.Sheet4_12
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_22003 : p4_22003.accept 4 ⟨⟨122880000000,125440000000⟩,⟨204800000000,207360000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22019 : p4_22019.accept 4 ⟨⟨122880000000,125440000000⟩,⟨207360000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22003_22027 : f4_22003_22027.accept 4 ⟨⟨122880000000,125440000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22003 done_p4_22019 (by decide +kernel)
theorem done_p4_22031 : p4_22031.accept 4 ⟨⟨125440000000,128000000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22003_22048 : f4_22003_22048.accept 4 ⟨⟨122880000000,128000000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22003_22027 done_p4_22031 (by decide +kernel)
theorem done_p4_22052 : p4_22052.accept 4 ⟨⟨122880000000,128000000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22003_22063 : f4_22003_22063.accept 4 ⟨⟨122880000000,128000000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22003_22048 done_p4_22052 (by decide +kernel)
theorem done_p4_22069 : p4_22069.accept 4 ⟨⟨128000000000,130560000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22080 : p4_22080.accept 4 ⟨⟨130560000000,133120000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22069_22095 : f4_22069_22095.accept 4 ⟨⟨128000000000,133120000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_22069 done_p4_22080 (by decide +kernel)
theorem done_p4_22099 : p4_22099.accept 4 ⟨⟨128000000000,133120000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22069_22116 : f4_22069_22116.accept 4 ⟨⟨128000000000,133120000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22069_22095 done_p4_22099 (by decide +kernel)
theorem done_f4_22003_22116 : f4_22003_22116.accept 4 ⟨⟨122880000000,133120000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22003_22063 done_f4_22069_22116 (by decide +kernel)
theorem done_p4_22122 : p4_22122.accept 4 ⟨⟨122880000000,128000000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22137 : p4_22137.accept 4 ⟨⟨122880000000,128000000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22122_22148 : f4_22122_22148.accept 4 ⟨⟨122880000000,128000000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22122 done_p4_22137 (by decide +kernel)
theorem done_p4_22153 : p4_22153.accept 4 ⟨⟨128000000000,133120000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_22168 : p4_22168.accept 4 ⟨⟨128000000000,133120000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_22153_22181 : f4_22153_22181.accept 4 ⟨⟨128000000000,133120000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_22153 done_p4_22168 (by decide +kernel)
theorem done_f4_22122_22181 : f4_22122_22181.accept 4 ⟨⟨122880000000,133120000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_22122_22148 done_f4_22153_22181 (by decide +kernel)
theorem done_f4_22003_22181 : f4_22003_22181.accept 4 ⟨⟨122880000000,133120000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_22003_22116 done_f4_22122_22181 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
