import Candidate.Sheet0_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_7780 : p0_7780.accept 0 ⟨⟨40960000000,61440000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7795 : p0_7795.accept 0 ⟨⟨40960000000,61440000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7780_7806 : f0_7780_7806.accept 0 ⟨⟨40960000000,61440000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7780 done_p0_7795 (by decide +kernel)
theorem done_p0_7811 : p0_7811.accept 0 ⟨⟨61440000000,81920000000⟩,⟨245760000000,266240000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7826 : p0_7826.accept 0 ⟨⟨61440000000,81920000000⟩,⟨266240000000,286720000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7811_7837 : f0_7811_7837.accept 0 ⟨⟨61440000000,81920000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7811 done_p0_7826 (by decide +kernel)
theorem done_f0_7780_7837 : f0_7780_7837.accept 0 ⟨⟨40960000000,81920000000⟩,⟨245760000000,286720000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7780_7806 done_f0_7811_7837 (by decide +kernel)
theorem done_p0_7843 : p0_7843.accept 0 ⟨⟨40960000000,61440000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7858 : p0_7858.accept 0 ⟨⟨40960000000,61440000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7843_7869 : f0_7843_7869.accept 0 ⟨⟨40960000000,61440000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7843 done_p0_7858 (by decide +kernel)
theorem done_p0_7874 : p0_7874.accept 0 ⟨⟨61440000000,81920000000⟩,⟨286720000000,307200000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_7889 : p0_7889.accept 0 ⟨⟨61440000000,81920000000⟩,⟨307200000000,327680000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_7874_7898 : f0_7874_7898.accept 0 ⟨⟨61440000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_7874 done_p0_7889 (by decide +kernel)
theorem done_f0_7843_7898 : f0_7843_7898.accept 0 ⟨⟨40960000000,81920000000⟩,⟨286720000000,327680000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_7843_7869 done_f0_7874_7898 (by decide +kernel)
theorem done_f0_7780_7898 : f0_7780_7898.accept 0 ⟨⟨40960000000,81920000000⟩,⟨245760000000,327680000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_7780_7837 done_f0_7843_7898 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
