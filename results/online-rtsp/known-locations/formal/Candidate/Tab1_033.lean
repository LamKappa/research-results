import Candidate.Sheet1_02
namespace OnlineRTSP.Enclose.Scroll
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem done_p1_3945 : p1_3945.accept 1 ⟨⟨35840000000,37120000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3952 : p1_3952.accept 1 ⟨⟨37120000000,37760000000⟩,⟨40960000000,42240000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3958 : p1_3958.accept 1 ⟨⟨37760000000,38400000000⟩,⟨40960000000,41600000000⟩⟩=true :=
  by decide +kernel
theorem done_p1_3978 : p1_3978.accept 1 ⟨⟨37760000000,38400000000⟩,⟨41600000000,42240000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3958_3987 : f1_3958_3987.accept 1 ⟨⟨37760000000,38400000000⟩,⟨40960000000,42240000000⟩⟩=true :=
  joinCheck (b:=true) done_p1_3958 done_p1_3978 (by decide +kernel)
theorem done_f1_3952_3987 : f1_3952_3987.accept 1 ⟨⟨37120000000,38400000000⟩,⟨40960000000,42240000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3952 done_f1_3958_3987 (by decide +kernel)
theorem done_p1_3989 : p1_3989.accept 1 ⟨⟨37120000000,38400000000⟩,⟨42240000000,43520000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3952_3990 : f1_3952_3990.accept 1 ⟨⟨37120000000,38400000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3952_3987 done_p1_3989 (by decide +kernel)
theorem done_f1_3945_3990 : f1_3945_3990.accept 1 ⟨⟨35840000000,38400000000⟩,⟨40960000000,43520000000⟩⟩=true :=
  joinCheck (b:=false) done_p1_3945 done_f1_3952_3990 (by decide +kernel)
theorem done_p1_3993 : p1_3993.accept 1 ⟨⟨35840000000,38400000000⟩,⟨43520000000,46080000000⟩⟩=true :=
  by decide +kernel
theorem done_f1_3945_3999 : f1_3945_3999.accept 1 ⟨⟨35840000000,38400000000⟩,⟨40960000000,46080000000⟩⟩=true :=
  joinCheck (b:=true) done_f1_3945_3990 done_p1_3993 (by decide +kernel)

end OnlineRTSP.Enclose.Scroll
