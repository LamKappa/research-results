import Candidate.Sheet3_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_16883 : p3_16883.accept 3 ⟨⟨81920000000,84480000000⟩,⟨122880000000,125440000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16909 : p3_16909.accept 3 ⟨⟨81920000000,84480000000⟩,⟨125440000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16883_16918 : f3_16883_16918.accept 3 ⟨⟨81920000000,84480000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16883 done_p3_16909 (by decide +kernel)
theorem done_p3_16922 : p3_16922.accept 3 ⟨⟨84480000000,87040000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16883_16937 : f3_16883_16937.accept 3 ⟨⟨81920000000,87040000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16883_16918 done_p3_16922 (by decide +kernel)
theorem done_p3_16942 : p3_16942.accept 3 ⟨⟨81920000000,84480000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_16963 : p3_16963.accept 3 ⟨⟨84480000000,87040000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16942_16982 : f3_16942_16982.accept 3 ⟨⟨81920000000,87040000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p3_16942 done_p3_16963 (by decide +kernel)
theorem done_f3_16883_16982 : f3_16883_16982.accept 3 ⟨⟨81920000000,87040000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_16883_16937 done_f3_16942_16982 (by decide +kernel)
theorem done_p3_16988 : p3_16988.accept 3 ⟨⟨87040000000,92160000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_17011 : p3_17011.accept 3 ⟨⟨87040000000,92160000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_16988_17027 : f3_16988_17027.accept 3 ⟨⟨87040000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_16988 done_p3_17011 (by decide +kernel)
theorem done_f3_16883_17027 : f3_16883_17027.accept 3 ⟨⟨81920000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_16883_16982 done_f3_16988_17027 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
