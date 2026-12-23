import Candidate.Sheet1_01
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_1932 : p1_1932.accept 1 ⟨⟨10240000000,15360000000⟩,⟨204800000000,209920000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_1947 : p1_1947.accept 1 ⟨⟨10240000000,15360000000⟩,⟨209920000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1932_1958 : f1_1932_1958.accept 1 ⟨⟨10240000000,15360000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1932 done_p1_1947 (by decide +kernel)
theorem done_p1_1963 : p1_1963.accept 1 ⟨⟨15360000000,20480000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1932_1981 : f1_1932_1981.accept 1 ⟨⟨10240000000,20480000000⟩,⟨204800000000,215040000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1932_1958 done_p1_1963 (by decide +kernel)
theorem done_p1_1987 : p1_1987.accept 1 ⟨⟨10240000000,15360000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2002 : p1_2002.accept 1 ⟨⟨10240000000,15360000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_1987_2013 : f1_1987_2013.accept 1 ⟨⟨10240000000,15360000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_1987 done_p1_2002 (by decide +kernel)
theorem done_p1_2018 : p1_2018.accept 1 ⟨⟨15360000000,20480000000⟩,⟨215040000000,220160000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_2033 : p1_2033.accept 1 ⟨⟨15360000000,20480000000⟩,⟨220160000000,225280000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_2018_2044 : f1_2018_2044.accept 1 ⟨⟨15360000000,20480000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_2018 done_p1_2033 (by decide +kernel)
theorem done_f1_1987_2044 : f1_1987_2044.accept 1 ⟨⟨10240000000,20480000000⟩,⟨215040000000,225280000000⟩⟩=true :=
  joinCheck (b:=false) done_f1_1987_2013 done_f1_2018_2044 (by decide +kernel)
theorem done_f1_1932_2044 : f1_1932_2044.accept 1 ⟨⟨10240000000,20480000000⟩,⟨204800000000,225280000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_1932_1981 done_f1_1987_2044 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
