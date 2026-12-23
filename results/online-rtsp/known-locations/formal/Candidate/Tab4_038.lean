import Candidate.Sheet4_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_4852 : p4_4852.accept 4 ⟨⟨66560000000,69120000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4869 : p4_4869.accept 4 ⟨⟨66560000000,69120000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4852_4880 : f4_4852_4880.accept 4 ⟨⟨66560000000,69120000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_4852 done_p4_4869 (by decide +kernel)
theorem done_p4_4887 : p4_4887.accept 4 ⟨⟨69120000000,70400000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_4903 : p4_4903.accept 4 ⟨⟨70400000000,71680000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4887_4920 : f4_4887_4920.accept 4 ⟨⟨69120000000,71680000000⟩,⟨117760000000,120320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_4887 done_p4_4903 (by decide +kernel)
theorem done_p4_4924 : p4_4924.accept 4 ⟨⟨69120000000,71680000000⟩,⟨120320000000,122880000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_4887_4935 : f4_4887_4935.accept 4 ⟨⟨69120000000,71680000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_4887_4920 done_p4_4924 (by decide +kernel)
theorem done_f4_4852_4935 : f4_4852_4935.accept 4 ⟨⟨66560000000,71680000000⟩,⟨117760000000,122880000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_4852_4880 done_f4_4887_4935 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
