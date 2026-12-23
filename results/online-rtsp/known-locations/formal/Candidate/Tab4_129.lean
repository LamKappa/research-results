import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_16621 : p4_16621.accept 4 ⟨⟨92160000000,94720000000⟩,⟨174080000000,176640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16636 : p4_16636.accept 4 ⟨⟨92160000000,94720000000⟩,⟨176640000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16621_16647 : f4_16621_16647.accept 4 ⟨⟨92160000000,94720000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16621 done_p4_16636 (by decide +kernel)
theorem done_p4_16651 : p4_16651.accept 4 ⟨⟨94720000000,97280000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16621_16668 : f4_16621_16668.accept 4 ⟨⟨92160000000,97280000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_16621_16647 done_p4_16651 (by decide +kernel)
theorem done_p4_16674 : p4_16674.accept 4 ⟨⟨92160000000,94720000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16699 : p4_16699.accept 4 ⟨⟨94720000000,97280000000⟩,⟨179200000000,181760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_16714 : p4_16714.accept 4 ⟨⟨94720000000,97280000000⟩,⟨181760000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_16699_16725 : f4_16699_16725.accept 4 ⟨⟨94720000000,97280000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_16699 done_p4_16714 (by decide +kernel)
theorem done_f4_16674_16725 : f4_16674_16725.accept 4 ⟨⟨92160000000,97280000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_16674 done_f4_16699_16725 (by decide +kernel)
theorem done_f4_16621_16725 : f4_16621_16725.accept 4 ⟨⟨92160000000,97280000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_16621_16668 done_f4_16674_16725 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
