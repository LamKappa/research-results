import Candidate.Sheet4_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_885 : p4_885.accept 4 ⟨⟨20480000000,30720000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_914 : p4_914.accept 4 ⟨⟨30720000000,35840000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_933 : p4_933.accept 4 ⟨⟨35840000000,40960000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_914_949 : f4_914_949.accept 4 ⟨⟨30720000000,40960000000⟩,⟨163840000000,174080000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_914 done_p4_933 (by decide +kernel)
theorem done_p4_953 : p4_953.accept 4 ⟨⟨30720000000,35840000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_966 : p4_966.accept 4 ⟨⟨35840000000,40960000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_953_982 : f4_953_982.accept 4 ⟨⟨30720000000,40960000000⟩,⟨174080000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_953 done_p4_966 (by decide +kernel)
theorem done_f4_914_982 : f4_914_982.accept 4 ⟨⟨30720000000,40960000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_914_949 done_f4_953_982 (by decide +kernel)
theorem done_f4_885_982 : f4_885_982.accept 4 ⟨⟨20480000000,40960000000⟩,⟨163840000000,184320000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_885 done_f4_914_982 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
