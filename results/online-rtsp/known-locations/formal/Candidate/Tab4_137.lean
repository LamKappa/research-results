import Candidate.Sheet4_09
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_17654 : p4_17654.accept 4 ⟨⟨102400000000,103680000000⟩,⟨174080000000,176640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17675 : p4_17675.accept 4 ⟨⟨103680000000,104960000000⟩,⟨174080000000,176640000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17654_17682 : f4_17654_17682.accept 4 ⟨⟨102400000000,104960000000⟩,⟨174080000000,176640000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17654 done_p4_17675 (by decide +kernel)
theorem done_p4_17687 : p4_17687.accept 4 ⟨⟨102400000000,104960000000⟩,⟨176640000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17654_17701 : f4_17654_17701.accept 4 ⟨⟨102400000000,104960000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_17654_17682 done_p4_17687 (by decide +kernel)
theorem done_p4_17706 : p4_17706.accept 4 ⟨⟨104960000000,107520000000⟩,⟨174080000000,176640000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17721 : p4_17721.accept 4 ⟨⟨104960000000,107520000000⟩,⟨176640000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17706_17734 : f4_17706_17734.accept 4 ⟨⟨104960000000,107520000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17706 done_p4_17721 (by decide +kernel)
theorem done_f4_17654_17734 : f4_17654_17734.accept 4 ⟨⟨102400000000,107520000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_17654_17701 done_f4_17706_17734 (by decide +kernel)
theorem done_p4_17739 : p4_17739.accept 4 ⟨⟨102400000000,104960000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17759 : p4_17759.accept 4 ⟨⟨104960000000,107520000000⟩,⟨179200000000,181760000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_17775 : p4_17775.accept 4 ⟨⟨104960000000,107520000000⟩,⟨181760000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_17759_17783 : f4_17759_17783.accept 4 ⟨⟨104960000000,107520000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_17759 done_p4_17775 (by decide +kernel)
theorem done_f4_17739_17783 : f4_17739_17783.accept 4 ⟨⟨102400000000,107520000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_17739 done_f4_17759_17783 (by decide +kernel)
theorem done_f4_17654_17783 : f4_17654_17783.accept 4 ⟨⟨102400000000,107520000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_17654_17734 done_f4_17739_17783 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
