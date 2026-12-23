import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_5182 : p0_5182.accept 0 ⟨⟨61440000000,71680000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5197 : p0_5197.accept 0 ⟨⟨61440000000,71680000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5182_5208 : f0_5182_5208.accept 0 ⟨⟨61440000000,71680000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5182 done_p0_5197 (by decide +kernel)
theorem done_p0_5213 : p0_5213.accept 0 ⟨⟨71680000000,81920000000⟩,⟨20480000000,30720000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5228 : p0_5228.accept 0 ⟨⟨71680000000,81920000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5213_5239 : f0_5213_5239.accept 0 ⟨⟨71680000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5213 done_p0_5228 (by decide +kernel)
theorem done_f0_5182_5239 : f0_5182_5239.accept 0 ⟨⟨61440000000,81920000000⟩,⟨20480000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5182_5208 done_f0_5213_5239 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
