import Candidate.Sheet4_07
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_13739 : p4_13739.accept 4 ⟨⟨81920000000,84480000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13764 : p4_13764.accept 4 ⟨⟨84480000000,87040000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13739_13781 : f4_13739_13781.accept 4 ⟨⟨81920000000,87040000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13739 done_p4_13764 (by decide +kernel)
theorem done_p4_13786 : p4_13786.accept 4 ⟨⟨81920000000,84480000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13807 : p4_13807.accept 4 ⟨⟨84480000000,87040000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13786_13830 : f4_13786_13830.accept 4 ⟨⟨81920000000,87040000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13786 done_p4_13807 (by decide +kernel)
theorem done_f4_13739_13830 : f4_13739_13830.accept 4 ⟨⟨81920000000,87040000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13739_13781 done_f4_13786_13830 (by decide +kernel)
theorem done_p4_13836 : p4_13836.accept 4 ⟨⟨87040000000,89600000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13853 : p4_13853.accept 4 ⟨⟨89600000000,92160000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13836_13864 : f4_13836_13864.accept 4 ⟨⟨87040000000,92160000000⟩,⟨122880000000,128000000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13836 done_p4_13853 (by decide +kernel)
theorem done_p4_13869 : p4_13869.accept 4 ⟨⟨87040000000,89600000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_13886 : p4_13886.accept 4 ⟨⟨89600000000,92160000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_13869_13897 : f4_13869_13897.accept 4 ⟨⟨87040000000,92160000000⟩,⟨128000000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_13869 done_p4_13886 (by decide +kernel)
theorem done_f4_13836_13897 : f4_13836_13897.accept 4 ⟨⟨87040000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_13836_13864 done_f4_13869_13897 (by decide +kernel)
theorem done_f4_13739_13897 : f4_13739_13897.accept 4 ⟨⟨81920000000,92160000000⟩,⟨122880000000,133120000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_13739_13830 done_f4_13836_13897 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
