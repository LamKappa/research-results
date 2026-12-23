import Candidate.Sheet1_00
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_860 : p1_860.accept 1 ⟨⟨10240000000,15360000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_877 : p1_877.accept 1 ⟨⟨10240000000,15360000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_860_888 : f1_860_888.accept 1 ⟨⟨10240000000,15360000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_860 done_p1_877 (by decide +kernel)
theorem done_p1_893 : p1_893.accept 1 ⟨⟨15360000000,17920000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_901 : p1_901.accept 1 ⟨⟨17920000000,20480000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_893_920 : f1_893_920.accept 1 ⟨⟨15360000000,20480000000⟩,⟨30720000000,35840000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_893 done_p1_901 (by decide +kernel)
theorem done_p1_924 : p1_924.accept 1 ⟨⟨15360000000,17920000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_932 : p1_932.accept 1 ⟨⟨17920000000,20480000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_924_949 : f1_924_949.accept 1 ⟨⟨15360000000,20480000000⟩,⟨35840000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_924 done_p1_932 (by decide +kernel)
theorem done_f1_893_949 : f1_893_949.accept 1 ⟨⟨15360000000,20480000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_893_920 done_f1_924_949 (by decide +kernel)
theorem done_f1_860_949 : f1_860_949.accept 1 ⟨⟨10240000000,20480000000⟩,⟨30720000000,40960000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_860_888 done_f1_893_949 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
