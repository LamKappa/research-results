import Candidate.Sheet3_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p3_1858 : p3_1858.accept 3 ⟨⟨10240000000,15360000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1873 : p3_1873.accept 3 ⟨⟨10240000000,15360000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1858_1884 : f3_1858_1884.accept 3 ⟨⟨10240000000,15360000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1858 done_p3_1873 (by decide +kernel)
theorem done_p3_1889 : p3_1889.accept 3 ⟨⟨15360000000,20480000000⟩,⟨245760000000,250880000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1910 : p3_1910.accept 3 ⟨⟨15360000000,20480000000⟩,⟨250880000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1889_1921 : f3_1889_1921.accept 3 ⟨⟨15360000000,20480000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1889 done_p3_1910 (by decide +kernel)
theorem done_f3_1858_1921 : f3_1858_1921.accept 3 ⟨⟨10240000000,20480000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1858_1884 done_f3_1889_1921 (by decide +kernel)
theorem done_p3_1927 : p3_1927.accept 3 ⟨⟨10240000000,15360000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1942 : p3_1942.accept 3 ⟨⟨10240000000,15360000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1927_1953 : f3_1927_1953.accept 3 ⟨⟨10240000000,15360000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1927 done_p3_1942 (by decide +kernel)
theorem done_p3_1958 : p3_1958.accept 3 ⟨⟨15360000000,20480000000⟩,⟨256000000000,261120000000⟩⟩=true :=
  by decide +kernel
theorem done_p3_1973 : p3_1973.accept 3 ⟨⟨15360000000,20480000000⟩,⟨261120000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f3_1958_1984 : f3_1958_1984.accept 3 ⟨⟨15360000000,20480000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p3_1958 done_p3_1973 (by decide +kernel)
theorem done_f3_1927_1984 : f3_1927_1984.accept 3 ⟨⟨10240000000,20480000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  joinCheck (b:=false) done_f3_1927_1953 done_f3_1958_1984 (by decide +kernel)
theorem done_f3_1858_1984 : f3_1858_1984.accept 3 ⟨⟨10240000000,20480000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_f3_1858_1921 done_f3_1927_1984 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
