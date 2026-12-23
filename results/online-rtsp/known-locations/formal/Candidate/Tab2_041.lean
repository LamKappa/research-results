import Candidate.Sheet2_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p2_4754 : p2_4754.accept 2 ⟨⟨112640000000,117760000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p2_4778 : p2_4778.accept 2 ⟨⟨117760000000,122880000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f2_4754_4789 : f2_4754_4789.accept 2 ⟨⟨112640000000,122880000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p2_4754 done_p2_4778 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
