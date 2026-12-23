import Candidate.Sheet4_13
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_24837 : p4_24837.accept 4 ⟨⟨122880000000,128000000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24852 : p4_24852.accept 4 ⟨⟨122880000000,128000000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24837_24865 : f4_24837_24865.accept 4 ⟨⟨122880000000,128000000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24837 done_p4_24852 (by decide +kernel)
theorem done_p4_24869 : p4_24869.accept 4 ⟨⟨128000000000,133120000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24886 : p4_24886.accept 4 ⟨⟨128000000000,133120000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24869_24902 : f4_24869_24902.accept 4 ⟨⟨128000000000,133120000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24869 done_p4_24886 (by decide +kernel)
theorem done_f4_24837_24902 : f4_24837_24902.accept 4 ⟨⟨122880000000,133120000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_24837_24865 done_f4_24869_24902 (by decide +kernel)
theorem done_p4_24907 : p4_24907.accept 4 ⟨⟨122880000000,128000000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24933 : p4_24933.accept 4 ⟨⟨128000000000,133120000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_24946 : p4_24946.accept 4 ⟨⟨128000000000,133120000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_24933_24957 : f4_24933_24957.accept 4 ⟨⟨128000000000,133120000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_24933 done_p4_24946 (by decide +kernel)
theorem done_f4_24907_24957 : f4_24907_24957.accept 4 ⟨⟨122880000000,133120000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_24907 done_f4_24933_24957 (by decide +kernel)
theorem done_f4_24837_24957 : f4_24837_24957.accept 4 ⟨⟨122880000000,133120000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_24837_24902 done_f4_24907_24957 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
