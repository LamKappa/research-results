import Candidate.Sheet0_06
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_10108 : p0_10108.accept 0 ⟨⟨143360000000,145920000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10111 : p0_10111.accept 0 ⟨⟨145920000000,148480000000⟩,⟨30720000000,33280000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_10140 : p0_10140.accept 0 ⟨⟨145920000000,148480000000⟩,⟨33280000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10111_10157 : f0_10111_10157.accept 0 ⟨⟨145920000000,148480000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_10111 done_p0_10140 (by decide +kernel)
theorem done_f0_10108_10157 : f0_10108_10157.accept 0 ⟨⟨143360000000,148480000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p0_10108 done_f0_10111_10157 (by decide +kernel)
theorem done_p0_10161 : p0_10161.accept 0 ⟨⟨143360000000,148480000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10108_10182 : f0_10108_10182.accept 0 ⟨⟨143360000000,148480000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f0_10108_10157 done_p0_10161 (by decide +kernel)
theorem done_p0_10183 : p0_10183.accept 0 ⟨⟨148480000000,153600000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_10108_10183 : f0_10108_10183.accept 0 ⟨⟨143360000000,153600000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_10108_10182 done_p0_10183 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
