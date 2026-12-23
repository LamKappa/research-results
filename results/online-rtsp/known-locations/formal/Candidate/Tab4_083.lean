import Candidate.Sheet4_05
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_10865 : p4_10865.accept 4 ⟨⟨61440000000,66560000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10886 : p4_10886.accept 4 ⟨⟨61440000000,66560000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10865_10897 : f4_10865_10897.accept 4 ⟨⟨61440000000,66560000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10865 done_p4_10886 (by decide +kernel)
theorem done_p4_10903 : p4_10903.accept 4 ⟨⟨66560000000,71680000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10916 : p4_10916.accept 4 ⟨⟨66560000000,69120000000⟩,⟨250880000000,253440000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_10934 : p4_10934.accept 4 ⟨⟨66560000000,69120000000⟩,⟨253440000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10916_10955 : f4_10916_10955.accept 4 ⟨⟨66560000000,69120000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10916 done_p4_10934 (by decide +kernel)
theorem done_p4_10958 : p4_10958.accept 4 ⟨⟨69120000000,71680000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_10916_10964 : f4_10916_10964.accept 4 ⟨⟨66560000000,71680000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_10916_10955 done_p4_10958 (by decide +kernel)
theorem done_f4_10903_10964 : f4_10903_10964.accept 4 ⟨⟨66560000000,71680000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_10903 done_f4_10916_10964 (by decide +kernel)
theorem done_f4_10865_10964 : f4_10865_10964.accept 4 ⟨⟨61440000000,71680000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_10865_10897 done_f4_10903_10964 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
