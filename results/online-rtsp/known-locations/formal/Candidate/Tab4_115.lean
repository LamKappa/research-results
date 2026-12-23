import Candidate.Sheet4_08
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p4_14893 : p4_14893.accept 4 ⟨⟨97280000000,99840000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14914 : p4_14914.accept 4 ⟨⟨99840000000,102400000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14893_14927 : f4_14893_14927.accept 4 ⟨⟨97280000000,102400000000⟩,⟨153600000000,158720000000⟩⟩=true :=
  joinCheck (b:=false) done_p4_14893 done_p4_14914 (by decide +kernel)
theorem done_p4_14933 : p4_14933.accept 4 ⟨⟨97280000000,99840000000⟩,⟨158720000000,161280000000⟩⟩=true :=
  by decide +kernel
theorem done_p4_14948 : p4_14948.accept 4 ⟨⟨97280000000,99840000000⟩,⟨161280000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14933_14959 : f4_14933_14959.accept 4 ⟨⟨97280000000,99840000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_p4_14933 done_p4_14948 (by decide +kernel)
theorem done_p4_14964 : p4_14964.accept 4 ⟨⟨99840000000,102400000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  by decide +kernel
theorem done_f4_14933_14986 : f4_14933_14986.accept 4 ⟨⟨97280000000,102400000000⟩,⟨158720000000,163840000000⟩⟩=true :=
  joinCheck (b:=false) done_f4_14933_14959 done_p4_14964 (by decide +kernel)
theorem done_f4_14893_14986 : f4_14893_14986.accept 4 ⟨⟨97280000000,102400000000⟩,⟨153600000000,163840000000⟩⟩=true :=
  joinCheck (b:=true) done_f4_14893_14927 done_f4_14933_14986 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
