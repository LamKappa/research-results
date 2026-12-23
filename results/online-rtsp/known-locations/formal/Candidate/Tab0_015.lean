import Candidate.Sheet0_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_1902 : p0_1902.accept 0 ⟨⟨10240000000,20480000000⟩,⟨245760000000,256000000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1929 : p0_1929.accept 0 ⟨⟨10240000000,20480000000⟩,⟨256000000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1902_1950 : f0_1902_1950.accept 0 ⟨⟨10240000000,20480000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1902 done_p0_1929 (by decide +kernel)
theorem done_p0_1955 : p0_1955.accept 0 ⟨⟨10240000000,20480000000⟩,⟨266240000000,276480000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_1970 : p0_1970.accept 0 ⟨⟨10240000000,20480000000⟩,⟨276480000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1955_1981 : f0_1955_1981.accept 0 ⟨⟨10240000000,20480000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1955 done_p0_1970 (by decide +kernel)
theorem done_f0_1902_1981 : f0_1902_1981.accept 0 ⟨⟨10240000000,20480000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1902_1950 done_f0_1955_1981 (by decide +kernel)
theorem done_p0_1987 : p0_1987.accept 0 ⟨⟨10240000000,20480000000⟩,⟨286720000000,296960000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2006 : p0_2006.accept 0 ⟨⟨10240000000,20480000000⟩,⟨296960000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_1987_2017 : f0_1987_2017.accept 0 ⟨⟨10240000000,20480000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_1987 done_p0_2006 (by decide +kernel)
theorem done_p0_2022 : p0_2022.accept 0 ⟨⟨10240000000,20480000000⟩,⟨307200000000,317440000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_2037 : p0_2037.accept 0 ⟨⟨10240000000,20480000000⟩,⟨317440000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_2022_2048 : f0_2022_2048.accept 0 ⟨⟨10240000000,20480000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_2022 done_p0_2037 (by decide +kernel)
theorem done_f0_1987_2048 : f0_1987_2048.accept 0 ⟨⟨10240000000,20480000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1987_2017 done_f0_2022_2048 (by decide +kernel)
theorem done_f0_1902_2048 : f0_1902_2048.accept 0 ⟨⟨10240000000,20480000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_1902_1981 done_f0_1987_2048 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
