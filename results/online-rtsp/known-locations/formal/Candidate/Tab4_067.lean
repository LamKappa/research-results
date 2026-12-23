import Candidate.Sheet4_04
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_8707 : p4_8707.accept 4 ⟨⟨61440000000,66560000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8733 : p4_8733.accept 4 ⟨⟨61440000000,66560000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8707_8749 : f4_8707_8749.accept 4 ⟨⟨61440000000,66560000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_8707 done_p4_8733 (by decide +kernel)
theorem done_p4_8756 : p4_8756.accept 4 ⟨⟨66560000000,69120000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8780 : p4_8780.accept 4 ⟨⟨69120000000,71680000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8756_8791 : f4_8756_8791.accept 4 ⟨⟨66560000000,71680000000⟩,⟨174080000000,179200000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8756 done_p4_8780 (by decide +kernel)
theorem done_p4_8797 : p4_8797.accept 4 ⟨⟨66560000000,69120000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_8817 : p4_8817.accept 4 ⟨⟨69120000000,71680000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_8797_8826 : f4_8797_8826.accept 4 ⟨⟨66560000000,71680000000⟩,⟨179200000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_8797 done_p4_8817 (by decide +kernel)
theorem done_f4_8756_8826 : f4_8756_8826.accept 4 ⟨⟨66560000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_8756_8791 done_f4_8797_8826 (by decide +kernel)
theorem done_f4_8707_8826 : f4_8707_8826.accept 4 ⟨⟨61440000000,71680000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_8707_8749 done_f4_8756_8826 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
