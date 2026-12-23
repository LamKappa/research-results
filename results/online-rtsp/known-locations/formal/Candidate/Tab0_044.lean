import Candidate.Sheet0_03
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p0_5422 : p0_5422.accept 0 ⟨⟨46080000000,48640000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p0_5437 : p0_5437.accept 0 ⟨⟨46080000000,48640000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5422_5450 : f0_5422_5450.accept 0 ⟨⟨46080000000,48640000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_p0_5422 done_p0_5437 (by decide +kernel)
theorem done_p0_5454 : p0_5454.accept 0 ⟨⟨48640000000,51200000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f0_5422_5475 : f0_5422_5475.accept 0 ⟨⟨46080000000,51200000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=false) done_f0_5422_5450 done_p0_5454 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
